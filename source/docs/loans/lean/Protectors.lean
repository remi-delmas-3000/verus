/-
  A per-byte permission machine with protector end accesses.
  Run with python3 docs/loans/check.py --lean from source/.
  The frontend supplies path membership, sibling masks and event order.
  This model checks the reduction for those events, not their extraction.
-/
import ModularLoans

set_option autoImplicit false
namespace Protectors
open ModularLoans

-- Only ordinary bytes, with strong reference protectors. A name may
-- be selected before it exists. No name reuse or deallocation.
inductive Perm where
  | future | reserved | conflicted | active | frozen | disabled
  deriving DecidableEq, Repr

structure Log where
  prot : Bool
  seen : Bool
  wrote : Bool
  deriving DecidableEq, Repr

open Perm

-- Regular actions apply in every monitor. End accesses are handled separately.
inductive Act where
  | idle
  | create (mutableRef protect hit : Bool)
  | own (write : Bool)
  | foreign (write : Bool)
  | clear

def record (h : Log) : Act → Log
  | .create _ prot hit => ⟨prot, hit, false⟩
  | .own write => { h with seen := true, wrote := h.wrote || write }
  | .clear => { h with prot := false }
  | _ => h

def damage (prot write : Bool) (p : Perm) : Perm :=
  if p == future then future
  else if write then disabled
  else if p == reserved && prot then conflicted
  else if p == active then (if prot then disabled else frozen)
  else p

def allowed (h : Log) (p : Perm) : Act → Bool
  | .idle => true
  | .create .. => p == future
  | .own false => p != future && p != disabled
  | .own true => p == reserved || p == active || (p == conflicted && !h.prot)
  | .foreign write =>
      !(h.prot && h.seen && p != disabled && damage h.prot write p == disabled)
  | .clear => h.prot

def next (h : Log) (p : Perm) : Act → Perm
  | .create mutRef _ _ => if mutRef then reserved else frozen
  | .own true => active
  | .foreign write => damage h.prot write p
  | _ => p

-- A monitor may have missed a release which damaged the real permission.
-- A protected, already accessed loan cannot have been silently disabled.
def behind (h : Log) (p q : Perm) : Bool :=
  p == q ||
  (p == reserved && q == conflicted) ||
  (!h.prot && p == active && q == frozen) ||
  (p != future && q == disabled && !(h.prot && h.seen))

theorem refl (h : Log) (p : Perm) : behind h p p := by
  cases p <;> simp [behind]

-- Both guards agree on a foreign access. If it changes the full permission,
-- the monitor that applies it catches up, even if it was previously behind.
theorem foreign_facts (h : Log) (p q : Perm) (write : Bool)
    (le : behind h p q) :
    let a := Act.foreign write
    (allowed h p a = allowed h q a) ∧
    (allowed h q a → behind h (next h p a) (next h q a) ∧
      behind h p (next h q a) ∧
      (next h q a ≠ q → next h p a = next h q a)) := by
  obtain ⟨prot, seen, wrote⟩ := h
  revert le
  cases prot <;> cases seen <;> cases p <;> cases q <;> cases write <;> decide +revert

theorem regular_facts (h : Log) (p q : Perm) (a : Act) (le : behind h p q)
    (ok : allowed h q a) :
    allowed h p a ∧ behind (record h a) (next h p a) (next h q a) := by
  cases a with
  | idle => exact ⟨rfl, le⟩
  | foreign wr =>
    have facts := foreign_facts h p q wr le
    exact ⟨facts.1.trans ok, (facts.2 ok).1⟩
  | create m prot hit =>
    refine ⟨?_, refl _ _⟩
    simp only [allowed, beq_iff_eq] at ok ⊢
    subst q
    cases p <;> simp [behind] at le ⊢
  | clear =>
    obtain ⟨prot, seen, wrote⟩ := h
    revert le ok
    cases prot <;> cases seen <;> cases p <;> cases q <;> decide +revert
  | own wr =>
    obtain ⟨prot, seen, wrote⟩ := h
    revert le ok
    cases prot <;> cases seen <;> cases p <;> cases q <;> cases wr <;> decide +revert

-- A real permission q for W and all the views p T of that same W.
variable {Tag : Type}

structure Column (h : Log) (q : Perm) (p : Tag → Perm) : Prop where
  le : ∀ t, behind h (p t) q
  witness : ∃ t, p t = q

-- All views take an ordinary step. The previous witness remains exact.
theorem ordinary (h : Log) (q : Perm) (p : Tag → Perm)
    (rel : Column h q p) (a : Act) :
    (allowed h q a ↔ ∀ t, allowed h (p t) a) ∧
    (allowed h q a → Column (record h a) (next h q a) (fun t => next h (p t) a)) := by
  obtain ⟨u, same⟩ := rel.witness
  refine ⟨⟨fun ok t => (regular_facts _ _ _ _ (rel.le t) ok).1, ?_⟩, ?_⟩
  · intro all
    rw [← same]
    exact all u
  · intro ok
    exact ⟨fun t => (regular_facts _ _ _ _ (rel.le t) ok).2,
      u, congrArg (fun x => next h x a) same⟩

variable [DecidableEq Tag]

-- Only the view watching T = source applies this foreign end access.
def selected (source t : Tag) (wr : Bool) : Act :=
  if t = source then .foreign wr else .idle

theorem release (h : Log) (q : Perm) (p : Tag → Perm)
    (rel : Column h q p) (source : Tag) (wr : Bool) :
    (allowed h q (.foreign wr) ↔ ∀ t, allowed h (p t) (selected source t wr)) ∧
    (allowed h q (.foreign wr) →
      Column h (next h q (.foreign wr)) (fun t => next h (p t) (selected source t wr))) := by
  have law := foreign_facts h (p source) q wr (rel.le source)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ok t
    unfold selected
    split
    · subst t
      exact law.1.trans ok
    · rfl
  · intro all
    rw [← law.1]
    simpa [selected] using all source
  · intro ok
    refine ⟨?_, ?_⟩
    · intro t
      have facts := (foreign_facts h (p t) q wr (rel.le t)).2 ok
      simp only [selected]
      split
      · exact facts.1
      · exact facts.2.1
    · by_cases changed : next h q (.foreign wr) = q
      · obtain ⟨t, eq⟩ := rel.witness
        refine ⟨t, ?_⟩
        simp only [selected, eq]
        split
        · rfl
        · exact changed.symm
      · exact ⟨source, by simpa [selected] using (law.2 ok).2.2 changed⟩

-- For an ordinary event the path of the access determines an action at
-- each tag. The two parts of release are separate: end accesses precede
-- clearing the frame's protection flags.
inductive Event (Tag : Type) where
  | regular (actions : Tag → Act)
  | ending (source : Tag) (peer : Tag → Bool)

abbrev Forest (Tag : Type) := Tag → Log × Perm
structure View where
  w : Log
  t : Log
  perm : Perm

def keepLog (e : Event Tag) (w : Tag) (h : Log) : Log :=
  match e with
  | .regular acts => record h (acts w)
  | .ending .. => h

def fullAct (e : Event Tag) (w : Tag) (g : Forest Tag) : Act :=
  match e with
  | .regular acts => acts w
  | .ending t peer =>
    if peer w && (g t).1.prot && (g t).1.seen then .foreign (g t).1.wrote else .idle

def localAct (e : Event Tag) (w t : Tag) (history : Log) : Act :=
  match e with
  | .regular acts => acts w
  | .ending source peer =>
    if t = source ∧ (peer w && history.prot && history.seen) then .foreign history.wrote else .idle

theorem event_column (e : Event Tag) (g : Forest Tag) (w : Tag) (p : Tag → Perm)
    (rel : Column (g w).1 (g w).2 p) :
    let h := (g w).1
    let q := (g w).2
    let a := fullAct e w g
    let b := fun t => localAct e w t (g t).1
    (allowed h q a ↔ ∀ t, allowed h (p t) (b t)) ∧
    (allowed h q a →
      Column (keepLog e w h) (next h q a) (fun t => next h (p t) (b t))) := by
  dsimp only
  cases e with
  | regular acts => exact ordinary _ _ _ rel (acts w)
  | ending source peer =>
    by_cases hit : (peer w && (g source).1.prot && (g source).1.seen) = true
    · have sync (t : Tag) :
          localAct (.ending source peer) w t (g t).1 = selected source t (g source).1.wrote := by
        by_cases eq : t = source
        · subst t
          simp [localAct, selected, hit]
        · simp [localAct, selected, eq]
      simp only [sync, fullAct, hit, ite_true, keepLog]
      exact release _ _ _ rel source _
    · have miss (t : Tag) : localAct (.ending source peer) w t (g t).1 = .idle := by
        by_cases eq : t = source
        · subst t
          simp [localAct, hit]
        · simp [localAct, eq]
      simp only [miss, fullAct, hit, keepLog]
      exact ordinary _ _ _ rel .idle

abbrev Family (Tag : Type) := Tag × Tag → View

structure Related (g : Forest Tag) (a : Family Tag) : Prop where
  logs : ∀ w t, (a (w,t)).w = (g w).1 ∧ (a (w,t)).t = (g t).1
  perms : ∀ w, Column (g w).1 (g w).2 (fun t => (a (w,t)).perm)

def fullOK (e : Event Tag) (g : Forest Tag) : Prop :=
  ∀ w, allowed (g w).1 (g w).2 (fullAct e w g)

def localOK (e : Event Tag) (i : Tag × Tag) (x : View) : Prop :=
  allowed x.w x.perm (localAct e i.1 i.2 x.t)

def fullStep (e : Event Tag) (g : Forest Tag) : Forest Tag :=
  fun w => (keepLog e w (g w).1, next (g w).1 (g w).2 (fullAct e w g))

def localStep (e : Event Tag) (i : Tag × Tag) (x : View) : View :=
  ⟨keepLog e i.1 x.w, keepLog e i.2 x.t, next x.w x.perm (localAct e i.1 i.2 x.t)⟩

variable {g : Forest Tag} {a : Family Tag}

theorem guards (e : Event Tag) (r : Related g a) :
    fullOK e g ↔ ∀ i, localOK e i (a i) := by
  constructor
  · rintro ok ⟨w,t⟩
    simp only [localOK, (r.logs w t).1, (r.logs w t).2]
    exact (event_column e g w _ (r.perms w)).1.mp (ok w) t
  · intro all w
    apply (event_column e g w _ (r.perms w)).1.mpr
    intro t
    simpa only [localOK, (r.logs w t).1, (r.logs w t).2] using all (w,t)

theorem advance (e : Event Tag) (r : Related g a) (ok : fullOK e g) :
    Related (fullStep e g) (fun i => localStep e i (a i)) := by
  constructor
  · intro w t
    simp only [localStep, fullStep, (r.logs w t).1, (r.logs w t).2, and_self]
  · intro w
    simp only [localStep, fullStep, fun t => (r.logs w t).1, fun t => (r.logs w t).2]
    exact (event_column e g w _ (r.perms w)).2 (ok w)

-- This instance uses the generic call theorem. Ordinary control can depend
-- on the shared result of any event, chosen by an observer-independent function.
variable {V : Type}

def full (out : Event Tag → V → V) (e : Event Tag) : Action V (Forest Tag) where
  ok _ s := fullOK e s
  post v s u h := u = out e v ∧ h = fullStep e s

def watch (out : Event Tag → V → V) (i : Tag × Tag) (e : Event Tag) : Action V View where
  ok _ x := localOK e i x
  post v x u y := u = out e v ∧ y = localStep e i x

theorem step_exact (out : Event Tag → V → V) (e : Event Tag) :
    Exact (fun _ => Related) (full out e) (fun i => watch out i e) := by
  refine ⟨⟨fun _ _ _ r ok => (guards e r).mpr ok, ?_⟩,
    fun _ _ _ r ok => (guards e r).mp ok, ?_⟩
  · rintro v g a r ok _ _ ⟨rfl, rfl⟩
    exact ⟨_, advance e r ((guards e r).mpr ok), fun _ => ⟨rfl, rfl⟩⟩
  · rintro v g a r ok i _ _ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, advance e r ok, fun _ => ⟨rfl, rfl⟩, rfl⟩

def initial (g : Forest Tag) : Family Tag :=
  fun (w,t) => ⟨(g w).1, (g t).1, (g w).2⟩

omit [DecidableEq Tag] in
theorem initial_related (g : Forest Tag) : Related g (initial g) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun w => ⟨fun _ => refl _ _, w, rfl⟩⟩

theorem reduction (out : Event Tag → V → V) (body : Body V (Event Tag)) (v : V)
    (g : Forest Tag) :
    (body.eval (full out)).ok v g ↔
      ∀ i, (body.eval (watch out i)).ok v (initial g i) :=
  same_verdict (watch := watch out) (step_exact out) body (initial_related g)

-- A provider can publish a looser relation for each watch. It then keeps
-- coverage (sufficient for sound client proofs), possibly losing precision.
theorem provider (out : Event Tag → V → V) (body : Body V (Event Tag))
    (spec : Tag × Tag → Action V View)
    (verified : ∀ i, Implements (body.eval (watch out i)) (spec i)) :
    Covers (fun _ => Related) (body.eval (full out)) spec :=
  (body_exact (watch := watch out) (step_exact out) body).toCovers.summarize verified

-- A critical pair of schedules at the second byte of an array.
-- true names T. false names W. T is already protected and read on entry.
-- W is created later at the first byte, without a creation read here.
namespace Example

def start : Forest Bool
  | true => (⟨true, true, false⟩, reserved)
  | false => (⟨false, false, false⟩, future)

def useTag (through wr : Bool) : Event Bool :=
  .regular (fun w => if w = through then .own wr else .foreign wr)

def birth : Event Bool :=
  .regular (fun w => if w then .idle else .create true false false)

def finish : Event Bool := .ending true Bool.not
def clear : Event Bool := .regular (fun w => if w then .clear else .idle)

def trace (wr : Bool) : List (Event Bool) :=
  [useTag true wr, birth, finish, clear, useTag false true]

-- Decide each projected trace, checking every event in order.
def passes (i : Bool × Bool) (x : View) : List (Event Bool) → Bool
  | [] => true
  | e :: es =>
    allowed x.w x.perm (localAct e i.1 i.2 x.t) && passes i (localStep e i x) es

def program : List (Event Bool) → Body Unit (Event Bool)
  | [] => .done
  | e :: es => .act e (fun _ => program es)

def keep (_ : Event Bool) : Unit → Unit := id

theorem computes (i : Bool × Bool) (es : List (Event Bool)) (x : View) :
    ((program es).eval (watch keep i)).ok () x ↔ passes i x es = true := by
  induction es generalizing x with
  | nil => exact iff_of_true trivial rfl
  | cons e es ih =>
    simp only [program, Body.eval, Action.bind, Action.wp, watch, localOK, passes,
      Bool.and_eq_true]
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro cont
      exact (ih _).mp (cont () _ ⟨trivial, rfl⟩)
    · rintro success ⟨⟩ y ⟨_, rfl⟩
      exact (ih _).mpr success

theorem test (wr : Bool) :
    ((program (trace wr)).eval (full keep)).ok () start ↔
      ∀ i, passes i (initial start i) (trace wr) = true := by
  rw [reduction]
  exact forall_congr' (fun i => computes i _ _)

theorem read_allowed : ((program (trace false)).eval (full keep)).ok () start := by
  apply (test false).mpr
  rintro ⟨w,t⟩
  cases w <;> cases t <;> decide

theorem write_rejected : ¬ ((program (trace true)).eval (full keep)).ok () start := by
  intro ok
  exact Bool.false_ne_true ((test true).mp ok (false, true))

-- Among all four choices exactly one detects the bad write.
theorem sole_witness (w t : Bool) :
    passes (w,t) (initial start (w,t)) (trace true) = false ↔
      w = false ∧ t = true := by
  cases w <;> cases t <;> decide

end Example

-- Lift the one-byte result to arbitrary byte identities. A separate index
-- checks whole-operation obligations even for an empty byte or tag type.
namespace Bytes

variable {Byte : Type}

structure Op (V Byte Tag : Type) where
  guard : V → Prop
  atByte : V → Byte → Event Tag
  output : V → V

abbrev Index (Byte Tag : Type) := Option (Byte × Tag × Tag)
abbrev Memory (Byte Tag : Type) := Byte → Forest Tag

def check (op : Op V Byte Tag) (v : V) (g : Memory Byte Tag) : Prop :=
  op.guard v ∧ ∀ b, fullOK (op.atByte v b) (g b)

def update (op : Op V Byte Tag) (v : V) (g : Memory Byte Tag) : Memory Byte Tag :=
  fun b => fullStep (op.atByte v b) (g b)

def checkAt (op : Op V Byte Tag) (v : V) (x : View) : Index Byte Tag → Prop
  | none => op.guard v
  | some (b,i) => localOK (op.atByte v b) i x

def updateAt (op : Op V Byte Tag) (v : V) (x : View) : Index Byte Tag → View
  | none => x
  | some (b,i) => localStep (op.atByte v b) i x

def allBytes (op : Op V Byte Tag) : Action V (Memory Byte Tag) where
  ok := check op
  post v g u h := u = op.output v ∧ h = update op v g

def atIndex (i : Index Byte Tag) (op : Op V Byte Tag) : Action V View where
  ok v x := checkAt op v x i
  post v x u y := u = op.output v ∧ y = updateAt op v x i

def invariant : Invariant (Index Byte Tag) V (Memory Byte Tag) View :=
  fun _ g a => ∀ b, Related (g b) (fun i => a (some (b,i)))

theorem exact_op (op : Op V Byte Tag) :
    Exact invariant (allBytes op) (fun i => atIndex i op) := by
  have equiv v g a (r : invariant v g a) :
      check op v g ↔ ∀ i, checkAt op v (a i) i := by
    constructor
    · rintro ⟨ok, good⟩ (_ | ⟨b,i⟩)
      · exact ok
      · exact (guards _ (r b)).mp (good b) i
    · intro h
      exact ⟨h none, fun b => (guards _ (r b)).mpr (fun i => h (some (b,i)))⟩
  have step v g a (r : invariant v g a) (ok : check op v g) :
      invariant (op.output v) (update op v g) (fun i => updateAt op v (a i) i) :=
    fun b => advance _ (r b) (ok.2 b)
  refine ⟨⟨fun v g a r => (equiv v g a r).mpr, ?_⟩, fun v g a r => (equiv v g a r).mp, ?_⟩
  · rintro v g a r ok _ _ ⟨rfl, rfl⟩
    exact ⟨_, step v g a r ((equiv v g a r).mpr ok), fun _ => ⟨rfl, rfl⟩⟩
  · rintro v g a r ok i _ _ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, step v g a r ok, fun _ => ⟨rfl, rfl⟩, rfl⟩

def init (g : Memory Byte Tag) : Index Byte Tag → View
  | none => ⟨⟨false, false, false⟩, ⟨false, false, false⟩, future⟩
  | some (b,i) => initial (g b) i

theorem reduction (body : Body V (Op V Byte Tag)) (v : V) (g : Memory Byte Tag) :
    (body.eval allBytes).ok v g ↔
      ∀ i, (body.eval (atIndex i)).ok v (init g i) :=
  same_verdict (R := invariant) (watch := atIndex) exact_op body (fun b => initial_related (g b))

theorem provider (body : Body V (Op V Byte Tag)) (spec : Index Byte Tag → Action V View)
    (verified : ∀ i, Implements (body.eval (atIndex i)) (spec i)) :
    Covers invariant (body.eval allBytes) spec :=
  (body_exact (watch := atIndex) exact_op body).toCovers.summarize verified

-- Compare a caller of hidden providers with a caller of their full bodies.
-- A provider can also represent a single primitive. Names are arbitrary.
variable {Name : Type}

theorem modular_sound (impl : Name → Body V (Op V Byte Tag))
    (spec : Index Byte Tag → Name → Action V View)
    (verified : ∀ n i, Implements ((impl n).eval (atIndex i)) (spec i n))
    (caller : Body V Name) (v : V) (g : Memory Byte Tag)
    (checked : ∀ i, (caller.eval (spec i)).ok v (init g i)) :
    (caller.eval (fun n => (impl n).eval allBytes)).ok v g :=
  sound (R := invariant) (watch := spec) (fun n => provider (impl n) _ (verified n))
    caller (fun b => initial_related (g b)) checked

theorem modular_exact (impl : Name → Body V (Op V Byte Tag))
    (spec : Index Byte Tag → Name → Action V View)
    (verified : ∀ n i, Implements ((impl n).eval (atIndex i)) (spec i n))
    (precise : ∀ n i, Implements (spec i n) ((impl n).eval (atIndex i)))
    (caller : Body V Name) (v : V) (g : Memory Byte Tag) :
    (caller.eval (fun n => (impl n).eval allBytes)).ok v g ↔
      ∀ i, (caller.eval (spec i)).ok v (init g i) :=
  same_verdict (R := invariant) (watch := spec)
    (fun n => (body_exact (watch := atIndex) exact_op (impl n)).summarize
      (verified n) (precise n))
    caller (fun b => initial_related (g b))

end Bytes

end Protectors
