import Std

namespace Slitherlink

/-- Every possible assignment to a finite list of edges. -/
def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (assignments n).map (false :: ·) ++
           (assignments n).map (true :: ·)

theorem assignments_spec (n : Nat) (s : List Bool) :
    s ∈ assignments n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [assignments]
  | succ n ih =>
    cases s with
    | nil => simp [assignments]
    | cons b tail =>
      cases b <;> simp [assignments, ih]

/-- The reference exhaustive solver accepts any decidable board predicate. -/
def solve (n : Nat) (valid : List Bool → Bool) : List (List Bool) :=
  (assignments n).filter valid

theorem solve_sound_complete (n : Nat) (valid : List Bool → Bool)
    (s : List Bool) :
    s ∈ solve n valid ↔ s.length = n ∧ valid s = true := by
  simp [solve, assignments_spec]

/-- A local rule applies to every full assignment satisfying its predicate. -/
def forced (n : Nat) (valid : List Bool → Bool) (i : Nat) (v : Bool) : Bool :=
  (solve n valid).all (fun s => s[i]? == some v)

theorem forced_sound (n : Nat) (valid : List Bool → Bool)
    (i : Nat) (v : Bool) (s : List Bool)
    (hs : s.length = n) (hv : valid s = true)
    (hf : forced n valid i v = true) : s[i]? = some v := by
  have hm : s ∈ solve n valid := (solve_sound_complete n valid s).2 ⟨hs,hv⟩
  have ha := (List.all_eq_true.mp hf) s hm
  exact beq_iff_eq.mp ha

/-- Rejecting the opposite value is a sound deduction, if an edge exists. -/
theorem opposite_impossible (valid : List Bool → Prop) (s : List Bool)
    (i : Nat) (v : Bool) (hs : valid s) (hi : i < s.length)
    (h : ∀ t, valid t → t[i]? ≠ some (!v)) :
    s[i]? = some v := by
  have he : s[i]? = some s[i] := List.getElem?_eq_getElem hi
  have hn := h s hs
  cases hv : v <;> cases hb : s[i] <;> simp_all

end Slitherlink

