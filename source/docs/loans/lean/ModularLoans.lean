/-
  Modular safety for demonic loan monitors. Lean 4.35, core only.
  From source/ run
  lean +leanprover/lean4:v4.35.0 -DwarningAsError=true docs/loans/lean/ModularLoans.lean
-/
import Init

set_option autoImplicit false

namespace ModularLoans

-- V is shared across watches. It can carry values, permissions, the return
-- selector and control flow. M is either the full loan state or one monitor.
-- ok includes safety during the action, even if there is no normal exit.
structure Action (V M : Type) where
  ok : V → M → Prop
  post : V → M → V → M → Prop

variable {I V G L M Op : Type}

def Action.wp (f : Action V M) (q : V → M → Prop) (v : V) (m : M) : Prop :=
  f.ok v m ∧ ∀ u n, f.post v m u n → q u n

def Action.skip : Action V M where
  ok _ _ := True
  post v m u n := u = v ∧ n = m

-- A caller must accept every joint exit of the call. The next instruction
-- may depend on the returned value, never on the ghost watch.
def Action.bind (f : Action V M) (k : V → Action V M) : Action V M where
  ok v m := f.wp (fun u n => (k u).ok u n) v m
  post v m w o := ∃ u n, f.post v m u n ∧ (k u).post u n w o

-- A well-founded control tree. Each path is finite, with no uniform bound required.
inductive Body (V Op : Type) where
  | done
  | act (op : Op) (next : V → Body V Op)

def Body.eval (env : Op → Action V M) : Body V Op → Action V M
  | .done => .skip
  | .act op next => (env op).bind (fun u => (next u).eval env)

-- R can relate a whole family of approximations to the real state.
-- For direct projections take R v g a := ∀ i, a i = view i g.
abbrev Invariant (I V G L : Type) := V → G → (I → L) → Prop

def Admits (s : I → Action V L) (v : V) (a : I → L) : Prop :=
  ∀ i, (s i).ok v (a i)

def Exits (s : I → Action V L) (v : V) (a : I → L) (u : V) (b : I → L) : Prop :=
  ∀ i, (s i).post v (a i) u (b i)

-- Universal verification of one fixed watch implies full safety.
-- Each real exit has one common u and a compatible family of witnesses.
structure Covers (R : Invariant I V G L) (f : Action V G) (s : I → Action V L) : Prop where
  safe : ∀ v g a, R v g a → Admits s v a → f.ok v g
  exits : ∀ v g a, R v g a → Admits s v a →
    ∀ u h, f.post v g u h → ∃ b, R u h b ∧ Exits s v a u b

-- Conversely, on a safe input every *individual* local outcome must be
-- realizable. Different watches can use different executions for this proof.
structure Exact (R : Invariant I V G L) (f : Action V G) (s : I → Action V L)
    : Prop extends Covers R f s where
  admit : ∀ v g a, R v g a → f.ok v g → Admits s v a
  lift : ∀ v g a, R v g a → f.ok v g →
    ∀ i u l, (s i).post v (a i) u l →
      ∃ h b, f.post v g u h ∧ R u h b ∧ Exits s v a u b ∧ b i = l

variable {R : Invariant I V G L} {f : Action V G} {s : I → Action V L}
  {k : V → Action V G} {t : I → V → Action V L}

-- The callee's local verification condition. body may itself be Body.eval
-- with verified summaries for nested calls. A stronger post is allowed.
def Implements (body spec : Action V L) : Prop :=
  ∀ v l, spec.ok v l → body.wp (spec.post v l) v l

theorem Covers.summarize (body : Covers R f s) {spec : I → Action V L}
    (verified : ∀ i, Implements (s i) (spec i)) : Covers R f spec := by
  have checks v a (ok : Admits spec v a) : Admits s v a :=
    fun i => (verified i v (a i) (ok i)).1
  constructor
  · exact fun v g a r ok => body.safe v g a r (checks v a ok)
  · intro v g a r ok u h out
    obtain ⟨b, rb, hb⟩ := body.exits v g a r (checks v a ok) u h out
    exact ⟨b, rb, fun i => (verified i v (a i) (ok i)).2 u (b i) (hb i)⟩

-- One way to retain exactness when hiding a verified provider body.
-- Reverse refinement suffices. Only reachable related inputs matter in Exact.lift.
theorem Exact.summarize (body : Exact R f s) {spec : I → Action V L}
    (verified : ∀ i, Implements (s i) (spec i))
    (reverse : ∀ i, Implements (spec i) (s i)) : Exact R f spec := by
  refine ⟨body.toCovers.summarize verified, ?_, ?_⟩
  · intro v g a r ok i
    exact (reverse i v (a i) (body.admit v g a r ok i)).1
  · intro v g a r ok i u l out
    have entry := body.admit v g a r ok
    obtain ⟨h, b, real, rb, hb, eq⟩ :=
      body.lift v g a r ok i u l ((reverse i v (a i) (entry i)).2 u l out)
    refine ⟨h, b, real, rb, ?_, eq⟩
    intro j
    have accept := (reverse j v (a j) (entry j)).1
    exact (verified j v (a j) accept).2 u (b j) (hb j)

theorem Covers.bind (call : Covers R f s) (rest : ∀ u, Covers R (k u) (fun i => t i u)) :
    Covers R (f.bind k) (fun i => (s i).bind (t i)) := by
  constructor
  · intro v g a r ok
    have first : Admits s v a := fun i => (ok i).1
    refine ⟨call.safe v g a r first, ?_⟩
    intro u h out
    obtain ⟨b, rb, hb⟩ := call.exits v g a r first u h out
    exact (rest u).safe u h b rb (fun i => (ok i).2 u (b i) (hb i))
  · rintro v g a r ok w j ⟨u, h, out, last⟩
    obtain ⟨b, rb, hb⟩ := call.exits v g a r (fun i => (ok i).1) u h out
    obtain ⟨c, rc, hc⟩ := (rest u).exits u h b rb
      (fun i => (ok i).2 u (b i) (hb i)) w j last
    exact ⟨c, rc, fun i => ⟨u, b i, hb i, hc i⟩⟩

theorem Exact.bind (call : Exact R f s) (rest : ∀ u, Exact R (k u) (fun i => t i u)) :
    Exact R (f.bind k) (fun i => (s i).bind (t i)) := by
  refine ⟨call.toCovers.bind (t := t) (fun u => (rest u).toCovers), ?_, ?_⟩
  · intro v g a r ok i
    refine ⟨call.admit v g a r ok.1 i, ?_⟩
    intro u l out
    obtain ⟨h, b, real, rb, _, eq⟩ := call.lift v g a r ok.1 i u l out
    subst l
    exact (rest u).admit u h b rb (ok.2 u h real) i
  · rintro v g a r ok i w l ⟨u, m, out, last⟩
    obtain ⟨h, b, real, rb, hb, eq⟩ := call.lift v g a r ok.1 i u m out
    subst m
    obtain ⟨j, c, fin, rc, hc, same⟩ :=
      (rest u).lift u h b rb (ok.2 u h real) i w l last
    exact ⟨j, c, ⟨u, h, real, fin⟩, rc, fun d => ⟨u, b d, hb d, hc d⟩, same⟩

theorem exact_skip (R : Invariant I V G L) :
    Exact R .skip (fun _ => .skip) := by
  refine ⟨⟨fun _ _ _ _ _ => trivial, ?_⟩, fun _ _ _ _ _ _ => trivial, ?_⟩
  · rintro v g a r _ _ _ ⟨rfl, rfl⟩
    exact ⟨a, r, fun _ => ⟨rfl, rfl⟩⟩
  · rintro v g a r _ i _ _ ⟨rfl, rfl⟩
    exact ⟨g, a, ⟨rfl, rfl⟩, r, fun _ => ⟨rfl, rfl⟩, rfl⟩

variable {full : Op → Action V G} {watch : I → Op → Action V L}

theorem body_covers (ops : ∀ o, Covers R (full o) (fun i => watch i o))
    (p : Body V Op) : Covers R (p.eval full) (fun i => p.eval (watch i)) := by
  induction p with
  | done => exact (exact_skip R).toCovers
  | act o next ih =>
    exact (ops o).bind (t := fun i u => (next u).eval (watch i)) ih

theorem body_exact (ops : ∀ o, Exact R (full o) (fun i => watch i o))
    (p : Body V Op) : Exact R (p.eval full) (fun i => p.eval (watch i)) := by
  induction p with
  | done => exact exact_skip R
  | act o next ih =>
    exact (ops o).bind (t := fun i u => (next u).eval (watch i)) ih

theorem sound (ops : ∀ o, Covers R (full o) (fun i => watch i o))
    (p : Body V Op) {v g a} (init : R v g a)
    (checked : ∀ i, (p.eval (watch i)).ok v (a i)) :
    (p.eval full).ok v g :=
  (body_covers ops p).safe v g a init checked

theorem same_verdict (ops : ∀ o, Exact R (full o) (fun i => watch i o))
    (p : Body V Op) {v g a} (init : R v g a) :
    (p.eval full).ok v g ↔ ∀ i, (p.eval (watch i)).ok v (a i) :=
  ⟨(body_exact ops p).admit v g a init, (body_exact ops p).safe v g a init⟩

-- Even an imprecise verified summary cannot make a real failure disappear.
theorem failure_witness (ops : ∀ o, Covers R (full o) (fun i => watch i o))
    (p : Body V Op) {v g a} (init : R v g a) (bad : ¬ (p.eval full).ok v g) :
    ∃ i, ¬ (p.eval (watch i)).ok v (a i) := by
  classical
  exact Classical.byContradiction fun none =>
    bad (sound ops p init fun i => Classical.byContradiction fun fail => none ⟨i, fail⟩)

-- A different reference semantics checks *all* instances of the same
-- modular contract together, with one shared output u.
def together (s : I → Action V L) : Action V (I → L) where
  ok := Admits s
  post := Exits s

def sameFamily (I V L : Type) : Invariant I V (I → L) L := fun _ g a => g = a

theorem together_covers (s : I → Action V L) :
    Covers (sameFamily I V L) (together s) s := by
  constructor
  · rintro v g a (rfl : g = a) ok
    exact ok
  · rintro v g a (rfl : g = a) _ u h out
    exact ⟨h, rfl, out⟩

-- Each watch must admit the same set of shared outputs on a legal input.
-- The outgoing monitor states can differ arbitrarily across indices.
def Agree (s : I → Action V L) : Prop :=
  ∀ v a, Admits s v a → ∀ i u l, (s i).post v (a i) u l →
    ∀ j, ∃ m, (s j).post v (a j) u m

theorem together_exact_iff (s : I → Action V L) :
    Exact (sameFamily I V L) (together s) s ↔ Agree s := by
  constructor
  · intro e v a ok i u l out j
    obtain ⟨_, b, _, _, hb, _⟩ := e.lift v a a rfl ok i u l out
    exact ⟨b j, hb j⟩
  · classical
    intro agree
    refine ⟨together_covers s, ?_, ?_⟩
    · rintro v g a (rfl : g = a) ok
      exact ok
    · rintro v g a (rfl : g = a) ok i u l out
      have avail := agree v g ok i u l out
      let b := fun j => if j = i then l else Classical.choose (avail j)
      have all : Exits s v g u b := by
        intro j
        by_cases h : j = i
        · subst j
          simpa [b] using out
        · simpa [b, h] using Classical.choose_spec (avail j)
      exact ⟨b, b, all, rfl, all, by simp [b]⟩

-- Sharp single-call criterion. Q ranges over arbitrary pointwise demands
-- made by a continuation. A shared demand is the special case ignoring i,l.
theorem agree_iff_wp (s : I → Action V L) :
    Agree s ↔ ∀ v a (Q : I → V → L → Prop),
      (together s).wp (fun u b => ∀ i, Q i u (b i)) v a ↔
      ∀ i, (s i).wp (Q i) v (a i) := by
  constructor
  · intro agree v a Q
    constructor
    · intro all i
      refine ⟨all.1 i, ?_⟩
      intro u l out
      obtain ⟨_, b, _, _, joint, eq⟩ :=
        ((together_exact_iff s).mpr agree).lift v a a rfl all.1 i u l out
      subst l
      exact all.2 u b joint i
    · intro each
      exact ⟨fun i => (each i).1, fun u b out i => (each i).2 u (b i) (out i)⟩
  · intro equiv v a ok i u l out
    let Q : I → V → L → Prop := fun _ w _ => ∀ j, ∃ m, (s j).post v (a j) w m
    have joint : (together s).wp (fun w b => ∀ j, Q j w (b j)) v a :=
      ⟨ok, fun _ b exit _ j => ⟨b j, exit j⟩⟩
    exact ((equiv v a Q).mp joint i).2 u l out

theorem modular_verdict (env : I → Op → Action V L)
    (agree : ∀ o, Agree (fun i => env i o)) (p : Body V Op) (v : V) (a : I → L) :
    (p.eval (fun o => together (fun i => env i o))).ok v a ↔
      ∀ i, (p.eval (env i)).ok v (a i) :=
  same_verdict (watch := env) (fun o => (together_exact_iff _).mpr (agree o))
    p (v := v) (a := a) rfl

namespace TwoLoans

-- A toy value view of an initialized permission. No heap or linear logic.
-- A provider chooses a bit, stores it at the same address, and leaves
-- just the selected loan readable. Either loan may be selected.
structure Cell where
  addr : Nat
  bit : Bool

abbrev Loans := Bool → Bool

def pick : Action Cell Loans where
  ok _ g := ∀ j, g j = true
  post v _ u h := u.addr = v.addr ∧ h = fun j => j == u.bit

def pickAt (i : Bool) : Action Cell Bool where
  ok _ live := live = true
  post v _ u live' := u.addr = v.addr ∧ live' = (i == u.bit)

def read (j : Bool) : Action Cell Loans where
  ok _ g := g j = true
  post v g u h := u = v ∧ h = g

def readAt (i j : Bool) : Action Cell Bool where
  ok _ live := i = j → live = true
  post v live u live' := u = v ∧ live' = live

abbrev related := sameFamily Bool Cell Bool

theorem pick_exact : Exact related pick pickAt := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro v g a (rfl : g = a) ok
    exact ok
  · rintro v g a (rfl : g = a) _ u h ⟨addr, rfl⟩
    exact ⟨_, rfl, fun i => ⟨addr, rfl⟩⟩
  · rintro v g a (rfl : g = a) ok
    exact ok
  · rintro v g a (rfl : g = a) _ i u l ⟨addr, rfl⟩
    exact ⟨_, _, ⟨addr, rfl⟩, rfl, fun _ => ⟨addr, rfl⟩, rfl⟩

theorem read_exact (j : Bool) : Exact related (read j) (fun i => readAt i j) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro v g a (rfl : g = a) ok
    exact ok j rfl
  · rintro v g a (rfl : g = a) _ u h ⟨rfl, rfl⟩
    exact ⟨_, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rintro v g a (rfl : g = a) ok i rfl
    exact ok
  · rintro v g a (rfl : g = a) _ i u l ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩

inductive Instr where
  | call
  | use (j : Bool)

def real : Instr → Action Cell Loans
  | .call => pick
  | .use j => read j

def localOps (summary : Bool → Action Cell Bool) (i : Bool) : Instr → Action Cell Bool
  | .call => summary i
  | .use j => readAt i j

theorem exact_ops (o : Instr) : Exact related (real o) (fun i => localOps pickAt i o) := by
  cases o with
  | call => exact pick_exact
  | use j => exact read_exact j

-- Arbitrary finite callers may branch and call again.
theorem callers (p : Body Cell Instr) (v : Cell) (g : Loans) :
    (p.eval real).ok v g ↔ ∀ i, (p.eval (localOps pickAt i)).ok v (g i) :=
  same_verdict (watch := localOps pickAt) exact_ops p (a := g) rfl

def client (choose : Bool → Bool) : Body Cell Instr :=
  .act .call fun u => .act (.use (choose u.bit)) fun _ => .done

def initial : Loans := fun _ => true

theorem client_safe (v : Cell) : ((client id).eval real).ok v initial := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro u h ⟨_, rfl⟩
  exact ⟨by simp [real, read], fun _ _ _ => trivial⟩

theorem wrong_loan (v : Cell) : ¬ ((client Bool.not).eval real).ok v initial := by
  intro ok
  have bad := (ok.2 ⟨v.addr, false⟩ (fun j => j == false) ⟨rfl, rfl⟩).1
  exact Bool.false_ne_true bad

-- Both marginal effects are exact. Pairing them independently is too weak.
def loose (_ : Bool) : Action Cell Bool where
  ok _ live := live = true
  post v _ u _ := u.addr = v.addr

theorem loose_verified (i : Bool) : Implements (pickAt i) (loose i) :=
  fun _ _ ok => ⟨ok, fun _ _ h => h.1⟩

theorem loose_covers : Covers related pick loose :=
  pick_exact.toCovers.summarize loose_verified

-- Even analyzing every watch together with this same weak contract
-- leaves the impossible pair available.
theorem loose_together (v : Cell) :
    Agree loose ∧ ¬ ((together loose).bind (fun u => read u.bit)).ok v initial := by
  refine ⟨fun _ _ _ _ _ _ out _ => ⟨false, out⟩, ?_⟩
  intro ok
  exact Bool.false_ne_true (ok.2 v (fun _ => false) (fun _ => rfl))

theorem false_alarm (v : Cell) :
    ((client id).eval real).ok v initial ∧
    ¬ (∀ i, ((client id).eval (localOps loose i)).ok v (initial i)) := by
  refine ⟨client_safe v, ?_⟩
  intro ok
  have bad := ((ok false).2 ⟨v.addr, false⟩ false rfl).1
  exact Bool.false_ne_true (bad rfl)

end TwoLoans

-- A convenient sufficient condition for Agree. A shared choice c fixes
-- the value output and each local update. Several c can give the same u.
def byChoice {C : Type} (pre : I → V → L → Prop) (allowed : V → C → Prop)
    (result : V → C → V) (update : I → V → L → C → L) (i : I) : Action V L where
  ok := pre i
  post v l u m := ∃ c, allowed v c ∧ u = result v c ∧ m = update i v l c

theorem choice_agree {C : Type} (pre : I → V → L → Prop) (allowed : V → C → Prop)
    (result : V → C → V) (update : I → V → L → C → L) :
    Agree (byChoice pre allowed result update) := by
  rintro v a _ i u l ⟨c, hc, rfl, rfl⟩ j
  exact ⟨_, c, hc, rfl, rfl⟩

namespace Elsewhere

-- A shared bit y is known to be preserved only at watch true.
-- The client needs y at every watch. The local monitor carries no data.
def guarded (i : Bool) : Action Bool Unit where
  ok _ _ := True
  post y _ y' _ := i = true → y' = y

def uniform (_ : Bool) : Action Bool Unit where
  ok _ _ := True
  post y _ y' _ := y' = y

def demand (M : Type) : Action Bool M where
  ok y _ := y = true
  post y a u b := u = y ∧ b = a

def start : Bool → Unit := fun _ => ()

-- Conjoining all instances before checking the continuation succeeds.
-- Checking each instance with its own continuation fails at watch false.
theorem elsewhere :
    ((together guarded).bind (fun _ => demand _)).ok true start ∧
    ¬ (∀ i, ((guarded i).bind (fun _ => demand _)).ok true (start i)) := by
  refine ⟨⟨fun _ => trivial, fun _ _ out => out true rfl⟩, ?_⟩
  intro all
  exact Bool.false_ne_true ((all false).2 false () (fun e => nomatch e))

theorem no_agreement : ¬ Agree guarded := by
  intro agree
  obtain ⟨_, bad⟩ := agree true start (fun _ => trivial) false false ()
    (fun e => nomatch e) true
  exact Bool.false_ne_true (bad rfl)

-- Putting preservation into the ordinary value contract repairs the proof.
theorem repaired :
    Agree uniform ∧ ∀ i, ((uniform i).bind (fun _ => demand _)).ok true (start i) :=
  ⟨fun _ _ _ _ _ _ out _ => ⟨(), out⟩, fun _ => ⟨trivial, fun _ _ out => out⟩⟩

end Elsewhere

end ModularLoans
