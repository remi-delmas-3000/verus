/-
  Pointwise safety for finite traces. Checked with Lean 4.35.0 and core only.
  Run from source/ with
  lean +leanprover/lean4:v4.35.0 docs/loans/lean/Pointwise.lean
-/
import Init

set_option autoImplicit false

namespace Pointwise

universe u v w z

structure Machine (S : Type u) (E : Type v) where
  ok : S → E → Prop
  step : S → E → S

variable {S : Type u} {E : Type v} {I : Type w} {L : Type z}

-- The total transition on a forbidden event is irrelevant to Safe.
def Safe (m : Machine S E) (s : S) : List E → Prop
  | [] => True
  | e :: es => m.ok s e ∧ Safe m (m.step s e) es

def run (m : Machine S E) (s : S) : List E → S
  | [] => s
  | e :: es => run m (m.step s e) es

theorem run_append (m : Machine S E) (s : S) (xs ys : List E) :
    run m s (xs ++ ys) = run m (run m s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (m.step s x)

theorem safe_append (m : Machine S E) (s : S) (xs ys : List E) :
    Safe m s (xs ++ ys) ↔ Safe m s xs ∧ Safe m (run m s xs) ys := by
  induction xs generalizing s with
  | nil => simp [Safe, run]
  | cons x xs ih => simp only [List.cons_append, Safe, run, ih, and_assoc]

-- A conservative observer need only simulate permitted steps. The relation
-- can be many-to-many. Individual watches may report extra failures.
structure Simulation (m : Machine S E) (obs : I → Machine L E) where
  rel : I → S → L → Prop
  detect : ∀ s (a : I → L), (∀ i, rel i s (a i)) →
    ∀ e, (∀ i, (obs i).ok (a i) e) → m.ok s e
  advance : ∀ i s l e, rel i s l → m.ok s e → (obs i).ok l e →
    rel i (m.step s e) ((obs i).step l e)

theorem sound {m : Machine S E} {obs : I → Machine L E}
    (sim : Simulation m obs) (s : S) (a : I → L)
    (init : ∀ i, sim.rel i s (a i)) (xs : List E)
    (h : ∀ i, Safe (obs i) (a i) xs) : Safe m s xs := by
  induction xs generalizing s a with
  | nil => trivial
  | cons e es ih =>
    have ok := sim.detect s a init e (fun i => (h i).1)
    refine ⟨ok, ih (m.step s e) (fun i => (obs i).step (a i) e) ?_ ?_⟩
    · exact fun i => sim.advance i s (a i) e (init i) ok (h i).1
    · exact fun i => (h i).2

-- Exact projection is stronger. The event stream, including branch
-- decisions, is fixed before quantifying over indices.
structure Projection (m : Machine S E) (obs : I → Machine L E) where
  view : I → S → L
  guards : ∀ s e, m.ok s e ↔ ∀ i, (obs i).ok (view i s) e
  commutes : ∀ i s e, view i (m.step s e) = (obs i).step (view i s) e

variable {m : Machine S E} {obs : I → Machine L E}

theorem project_run (p : Projection m obs) (i : I) (s : S) (xs : List E) :
    p.view i (run m s xs) = run (obs i) (p.view i s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih => rw [run, run, ih, p.commutes]

theorem exact_safe (p : Projection m obs) (s : S) (xs : List E) :
    Safe m s xs ↔ ∀ i, Safe (obs i) (p.view i s) xs := by
  induction xs generalizing s with
  | nil => simp [Safe]
  | cons e es ih =>
    rw [Safe, p.guards, ih]
    simp only [p.commutes, Safe]
    constructor
    · exact fun h i => ⟨h.1 i, h.2 i⟩
    · exact fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩

-- A concrete failing prefix has a single fixed witness, with no earlier
-- rejection at that watch. No assumption that the index type is finite.
theorem first_failure (p : Projection m obs) (s : S) (xs : List E) (e : E)
    (prior : Safe m s xs) (bad : ¬ m.ok (run m s xs) e) :
    ∃ i, Safe (obs i) (p.view i s) xs ∧
      ¬ (obs i).ok (run (obs i) (p.view i s) xs) e := by
  classical
  apply Classical.byContradiction
  intro none
  apply bad
  apply (p.guards _ _).mpr
  intro i
  rw [project_run p]
  exact Classical.byContradiction fun fail =>
    none ⟨i, (exact_safe p s xs).mp prior i, fail⟩

-- Equality of a chosen component is enough. Other fields may change.
theorem frame {B : Type} (p : Projection m obs) (i : I) (read : L → B)
    (xs : List E) (s : S)
    (keep : ∀ e ∈ xs, ∀ l, read ((obs i).step l e) = read l) :
    read (p.view i (run m s xs)) = read (p.view i s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [run, ih (m.step s e) (fun d hd => keep d (List.mem_cons_of_mem _ hd)),
        p.commutes, keep e (List.mem_cons_self ..)]

-- A summary covers every real outcome under its entry premise. Outcomes
-- can contain return values, stores and tags alongside the final state.
def Covers {A B : Type} (actual contract : A → B → Prop) : Prop :=
  ∀ a b, actual a b → contract a b

def seqRel {A B C : Type} (f : A → B → Prop) (g : B → C → Prop) (a : A) (c : C) :=
  ∃ b, f a b ∧ g b c

theorem compose {A B C : Type} {f F : A → B → Prop} {g G : B → C → Prop}
    (hf : Covers f F) (hg : Covers g G) :
    Covers (seqRel f g) (seqRel F G) := by
  rintro a c ⟨b, h, k⟩
  exact ⟨b, hf a b h, hg b c k⟩

-- A provider's possible traces may depend on its input. A relational
-- summary must cover every actual exit and also entail prefix safety.
def Contract (machine : Machine S E) (traces : S → List E → Prop)
    (pre : S → Prop) (post : S → S → Prop) : Prop :=
  ∀ s xs, pre s → traces s xs → Safe machine s xs ∧ post s (run machine s xs)

theorem modular_safe
    {f g : S → List E → Prop} {P Q : S → Prop} {F G : S → S → Prop}
    (left : Contract m f P F) (right : Contract m g Q G)
    (bridge : ∀ s t, P s → F s t → Q t) (s : S) (xs ys : List E)
    (admit : P s) (hx : f s xs) (hy : g (run m s xs) ys) :
    Safe m s (xs ++ ys) ∧
    ∃ t, F s t ∧ G t (run m s (xs ++ ys)) := by
  obtain ⟨safeX, postX⟩ := left s xs admit hx
  obtain ⟨safeY, postY⟩ := right _ ys (bridge _ _ admit postX) hy
  rw [safe_append, run_append]
  exact ⟨⟨safeX, safeY⟩, _, postX, postY⟩

-- A write history can distinguish a write-back from a skip.
-- An event may touch an arbitrary subset of indices, including none.
namespace Writes

variable {A : Type}
abbrev Region (A : Type) := A → Prop

def ever (i : A) (rs : List (Region A)) : Prop := ∃ r ∈ rs, r i

def recorder (i : A) : Machine Prop (Region A) where
  ok _ _ := True
  step seen r := seen ∨ r i

theorem recorded (i : A) (seen : Prop) (rs : List (Region A)) :
    run (recorder i) seen rs ↔ seen ∨ ever i rs := by
  induction rs generalizing seen with
  | nil => simp [run, ever]
  | cons r rs ih =>
    rw [run, ih]
    simp [recorder, ever, or_assoc]

theorem no_write (i : A) (rs : List (Region A)) :
    ¬ run (recorder i) False rs ↔ ∀ r ∈ rs, ¬ r i := by
  simp [recorded, ever]

end Writes

namespace Memory

-- An atom is one slot in a fixed arena. Reallocation reuses the slot.
-- There are no references or allocation-generation semantics here.
inductive Op where
  | alloc | write | read | free

inductive Cell where
  | dead | uninit | ready

def allowed : Cell → Op → Prop
  | c, .alloc => c = .dead
  | c, .read => c = .ready
  | c, .write | c, .free => c ≠ .dead

def update (c : Cell) : Op → Cell
  | .alloc => .uninit
  | .write => .ready
  | .read => c
  | .free => .dead

abbrev Event (A : Type) := A × Op

def arena (A : Type) [DecidableEq A] : Machine (A → Cell) (Event A) where
  ok h e := allowed (h e.1) e.2
  step h e i := if i = e.1 then update (h e.1) e.2 else h i

def watch {A : Type} [DecidableEq A] (i : A) : Machine Cell (Event A) where
  ok c e := i = e.1 → allowed c e.2
  step c e := if i = e.1 then update c e.2 else c

def projection (A : Type) [DecidableEq A] : Projection (arena A) (@watch A _) where
  view i h := h i
  guards h e := by
    constructor
    · intro ok i eq
      subst i
      exact ok
    · exact fun all => all e.1 rfl
  commutes i h e := by
    by_cases eq : i = e.1 <;> simp [arena, watch, eq]

theorem arena_safe {A : Type} [DecidableEq A] (h : A → Cell) (xs : List (Event A)) :
    Safe (arena A) h xs ↔ ∀ i, Safe (watch i) (h i) xs :=
  exact_safe (projection A) h xs

theorem untouched {A : Type} [DecidableEq A] (i : A) (h : A → Cell)
    (xs : List (Event A)) (away : ∀ e ∈ xs, i ≠ e.1) :
    run (arena A) h xs i = h i := by
  apply frame (projection A) i id xs h
  intro e he l
  simp [watch, away e he]

example : Safe (arena Nat) (fun _ => .dead)
    [(3, .alloc), (3, .write), (3, .read), (3, .free)] := by
  simp [Safe, arena, allowed, update]

example : ¬ Safe (arena Nat) (fun _ => .dead)
    [(3, .alloc), (3, .write), (3, .free), (3, .read)] := by
  simp [Safe, arena, allowed, update]

example : ¬ Safe (arena Nat) (fun _ => .dead) [(3, .alloc), (3, .read)] := by
  simp [Safe, arena, allowed, update]

end Memory

-- One branch writes the left bit, the other the right bit. Both pointwise
-- projections admit true, but no single branch produces two true bits.
def pairOutcome (branch index : Bool) : Bool := branch == index

theorem lost_correlation :
    (∀ i, ∃ b, pairOutcome b i = true) ∧
    ¬ (∃ b, ∀ i, pairOutcome b i = true) := by
  decide

end Pointwise
