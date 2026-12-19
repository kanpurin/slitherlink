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

/-- A rectangular grid can be represented by numbered edges, each vertex's
incident edges, and the surrounding edges and clue for each numbered cell. -/
structure Board where
  edgeCount : Nat
  vertices : List (List Nat)
  clues : List (List Nat × Nat)

def selected (s : List Bool) (i : Nat) : Bool :=
  s[i]?.getD false

def count (s : List Bool) (ids : List Nat) : Nat :=
  (ids.filter (selected s)).length

def expand (b : Board) (s : List Bool) (reached : List Nat) : List Nat :=
  reached ++ (List.range b.edgeCount).filter (fun i =>
    selected s i && !reached.contains i &&
    b.vertices.any (fun ids => ids.contains i && ids.any reached.contains))

def flood (b : Board) (s : List Bool) : Nat → List Nat → List Nat
  | 0, reached => reached
  | n+1, reached =>
      let next := expand b s reached
      if next == reached then reached else flood b s n next

def connected (b : Board) (s : List Bool) : Bool :=
  let active := (List.range b.edgeCount).filter (selected s)
  match active with
  | [] => false
  | first :: _ =>
      let reached := flood b s b.edgeCount [first]
      active.all reached.contains

def vertexValid (s : List Bool) (ids : List Nat) : Bool :=
  count s ids == 0 || count s ids == 2

def clueValid (s : List Bool) (clue : List Nat × Nat) : Bool :=
  count s clue.1 == clue.2

def boardValid (b : Board) (s : List Bool) : Bool :=
  b.vertices.all (vertexValid s) && b.clues.all (clueValid s) && connected b s

def solveBoard (b : Board) : List (List Bool) :=
  solve b.edgeCount (boardValid b)

theorem solveBoard_sound_complete (b : Board) (s : List Bool) :
    s ∈ solveBoard b ↔ s.length = b.edgeCount ∧ boardValid b s = true := by
  exact solve_sound_complete b.edgeCount (boardValid b) s

theorem singleton_unique (b : Board) (s : List Bool)
    (h : solveBoard b = [s]) :
    s.length = b.edgeCount ∧ boardValid b s = true ∧
      ∀ t, t.length = b.edgeCount → boardValid b t = true → t = s := by
  have hm : s ∈ solveBoard b := by simp [h]
  have hv := (solveBoard_sound_complete b s).1 hm
  refine ⟨hv.1, hv.2, ?_⟩
  intro t ht hvalid
  have hin := (solveBoard_sound_complete b t).2 ⟨ht, hvalid⟩
  simpa [h] using hin

/-- A vertex or cell enumeration is a relaxation of the full board constraints.
Every completion is therefore represented by the local pattern predicate. -/
theorem relaxation_sound (n : Nat) (full relaxed : List Bool → Bool)
    (i : Nat) (v : Bool) (s : List Bool)
    (imp : ∀ t, full t = true → relaxed t = true)
    (hs : s.length = n) (hv : full s = true)
    (hf : forced n relaxed i v = true) : s[i]? = some v :=
  forced_sound n relaxed i v s hs (imp s hv) hf
end Slitherlink
