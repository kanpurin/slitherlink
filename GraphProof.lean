import Verified

namespace Slitherlink.Verified

def WellFormed (b : Board) : Prop :=
  ∀ ids ∈ b.vertices, ∀ i ∈ ids, i < b.edgeCount

def InRange (b : Board) (reached : List Nat) : Prop :=
  ∀ i ∈ reached, i < b.edgeCount

theorem expand_range {b : Board} {s : List Bool} {reached : List Nat}
    (hr : InRange b reached) : InRange b (expand b s reached) := by
  intro i hi
  rcases List.mem_append.mp hi with hold | hnew
  · exact hr i hold
  · exact List.mem_range.mp (List.mem_filter.mp hnew).1

theorem expand_nodup {b : Board} {s : List Bool} {reached : List Nat}
    (hn : reached.Nodup) : (expand b s reached).Nodup := by
  unfold expand
  apply List.nodup_append.mpr
  refine ⟨hn,List.filter_sublist.nodup List.nodup_range,?_⟩
  intro a ha c hc he
  subst c
  have hf := (List.mem_filter.mp hc).2
  simp [ha] at hf

theorem expand_grows {b : Board} {s : List Bool} {reached : List Nat}
    (h : expand b s reached ≠ reached) : reached.length < (expand b s reached).length := by
  unfold expand at *
  generalize he : (List.range b.edgeCount).filter (fun i =>
    selected s i && !reached.contains i &&
    b.vertices.any (fun ids => ids.contains i && ids.any reached.contains)) = added at *
  cases added <;> simp_all

theorem flood_fixed {b : Board} {s : List Bool} {reached : List Nat}
    (hr : InRange b reached) (hn : reached.Nodup) (fuel : Nat)
    (hb : b.edgeCount < reached.length + fuel) :
    expand b s (flood b s fuel reached) = flood b s fuel reached := by
  induction fuel generalizing reached with
  | zero =>
    have hlen := hn.length_le_of_subset (l₂:=List.range b.edgeCount)
      (fun i hi => List.mem_range.mpr (hr i hi))
    simp at hlen
    omega
  | succ fuel ih =>
    by_cases he : expand b s reached = reached
    · simp [flood,he]
    · have hg := expand_grows he
      have hb' : b.edgeCount < (expand b s reached).length + fuel := by omega
      simpa [flood,he] using ih (expand_range hr) (expand_nodup hn) hb'

theorem flood_contains {b : Board} {s : List Bool} {reached : List Nat}
    (fuel : Nat) {i : Nat} (h : i ∈ reached) : i ∈ flood b s fuel reached := by
  induction fuel generalizing reached with
  | zero => exact h
  | succ fuel ih =>
    simp [flood]
    split
    · exact h
    · exact ih (List.mem_append.mpr (Or.inl h))

theorem expand_adj {b : Board} {s : List Bool} {reached : List Nat} {ids : List Nat}
    {i j : Nat} (hids : ids ∈ b.vertices) (hi : i ∈ ids) (hj : j ∈ ids)
    (hr : i ∈ reached) (hjRange : j < b.edgeCount) (hs : selected s j = true) :
    j ∈ expand b s reached := by
  by_cases hm : j ∈ reached
  · exact List.mem_append.mpr (Or.inl hm)
  · apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hjRange,
      Bool.and_eq_true_iff.mpr ⟨by simp [hs,hm],List.any_eq_true.mpr
        ⟨ids,hids,by simp [hj]; exact ⟨i,hi,hr⟩⟩⟩⟩

theorem fixed_closed {b : Board} {s : List Bool} {reached : List Nat}
    (hw : WellFormed b) (hf : expand b s reached = reached) :
    SideClosed b s (fun i => reached.contains i) := by
  intro ids hids i hi j hj hsi hsj
  by_cases hm : i ∈ reached
  · have hmem := expand_adj hids hi hj hm (hw ids hids j hj) hsj
    rw [hf] at hmem
    simp [hm,hmem]
  · by_cases hn : j ∈ reached
    · have hmem := expand_adj hids hj hi hn (hw ids hids i hi) hsi
      rw [hf] at hmem
      exact False.elim (hm hmem)
    · simp [hm,hn]

/-- A graph has at least one active edge and no nontrivial partition of active
edges that separates adjacent active edges. This is the standard cut
characterization of connectivity for a finite undirected graph. -/
def GraphConnected (b : Board) (s : List Bool) : Prop :=
  (∃ i, i < b.edgeCount ∧ selected s i = true) ∧
  ∀ side : Nat → Bool, SideClosed b s side →
    ∀ i j, i < b.edgeCount → j < b.edgeCount →
      selected s i = true → selected s j = true → side i = side j

theorem connected_iff_graphConnected (b : Board) (s : List Bool) (hw : WellFormed b) :
    connected b s = true ↔ GraphConnected b s := by
  constructor
  · intro h
    constructor
    · unfold connected at h
      generalize he : (List.range b.edgeCount).filter (selected s) = active at h
      cases active with
      | nil => simp at h
      | cons first rest =>
        have hm : first ∈ (List.range b.edgeCount).filter (selected s) := by rw [he]; simp
        exact ⟨first,List.mem_range.mp (List.mem_filter.mp hm).1,(List.mem_filter.mp hm).2⟩
    · intro side hc i j hi hj hsi hsj
      exact connected_same_side hc h hi hj hsi hsj
  · intro ⟨⟨w,hwk,hws⟩,hcut⟩
    unfold connected
    generalize he : (List.range b.edgeCount).filter (selected s) = active
    have hwmem : w ∈ active := by rw [← he]; simp [hwk,hws]
    cases active with
    | nil => simp at hwmem
    | cons first rest =>
      have hm : first ∈ (List.range b.edgeCount).filter (selected s) := by rw [he]; simp
      obtain ⟨hfi,hfs⟩ := List.mem_filter.mp hm
      have hfr := List.mem_range.mp hfi
      let reached := flood b s b.edgeCount [first]
      have hf : expand b s reached = reached := flood_fixed
        (reached:=[first]) (by intro i hi; simp at hi; simpa [hi] using hfr)
        (by simp) b.edgeCount (by simp)
      have hc := fixed_closed hw hf
      apply List.all_eq_true.mpr
      intro i hi
      have him : i ∈ (List.range b.edgeCount).filter (selected s) := by rw [he]; exact hi
      obtain ⟨hir,his⟩ := List.mem_filter.mp him
      have heq := hcut (fun i => reached.contains i) hc i first (List.mem_range.mp hir) hfr his hfs
      have hfmem : first ∈ reached := flood_contains b.edgeCount (by simp)
      simpa [hfmem] using heq

theorem number_bits (s : List Bool) (ids : List Nat) :
    number (bits s ids) = count s ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    cases he : value s i <;> simp_all [number,bits,count,value,selected]

theorem vertex_rule (s : List Bool) (ids : List Nat) :
    ruleValid s (ids,[0,2]) = vertexValid s ids := by
  apply Bool.eq_iff_iff.mpr
  simp [ruleValid,number_bits,vertexValid]

theorem clue_rule (s : List Bool) (ids : List Nat) (n : Nat) :
    ruleValid s (ids,[n]) = clueValid s (ids,n) := by
  apply Bool.eq_iff_iff.mpr
  simp [ruleValid,number_bits,clueValid]

theorem flood_clues (n : Nat) (vs : List (List Nat)) (clues : List (List Nat × Nat))
    (s : List Bool) (fuel : Nat) (reached : List Nat) :
    flood ⟨n,vs,[]⟩ s fuel reached = flood ⟨n,vs,clues⟩ s fuel reached := by
  induction fuel generalizing reached with
  | zero => rfl
  | succ fuel ih =>
    simp only [flood]
    have he : expand ⟨n,vs,[]⟩ s reached = expand ⟨n,vs,clues⟩ s reached := rfl
    rw [he,ih]

theorem connected_clues (b : Board) (s : List Bool) :
    connected ⟨b.edgeCount,b.vertices,[]⟩ s = connected b s := by
  cases b with
  | mk n vs clues =>
    simp only [connected]
    split
    · rfl
    · rw [flood_clues]

theorem graphAccept_board (b : Board) (p : List Lit) (s : List Bool) :
    graphAccept b.edgeCount b.vertices (boardRules b.vertices b.clues) p s = true ↔
      p.all (holds s) = true ∧ boardValid b s = true := by
  simp [graphAccept,rulesValid,boardRules,vertex_rule,clue_rule,connected_clues,
    boardValid]
  constructor
  · intro ⟨⟨hp,hv,hc⟩,hconn⟩
    exact ⟨hp,⟨hv,hc⟩,hconn⟩
  · intro ⟨hp,⟨hv,hc⟩,hconn⟩
    exact ⟨⟨hp,hv,hc⟩,hconn⟩

theorem parseMarks_spec (marks : List Nat) (i : Nat) (v : Bool) :
    (i,v) ∈ parseMarks marks ↔ marks[i]? = some (if v then 2 else 1) := by
  unfold parseMarks
  constructor
  · intro h
    obtain ⟨j,hj,hv⟩ := List.mem_filterMap.mp h
    cases he : marks[j]? with
    | none => simp [he] at hv
    | some a =>
      by_cases h1 : a = 1
      · subst a; simp [he] at hv; obtain ⟨rfl,rfl⟩ := hv; exact he
      · by_cases h2 : a = 2
        · subst a; simp [he] at hv; obtain ⟨rfl,rfl⟩ := hv; exact he
        · simp [he,h1,h2] at hv
  · intro h
    have hi : i < marks.length := (List.getElem?_eq_some_iff.mp h).1
    apply List.mem_filterMap.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    cases v <;> simp_all


def ValidMarked (b : Board) (marks : List Nat) (s : List Bool) : Prop :=
  s.length = b.edgeCount ∧ (parseMarks marks).all (holds s) = true ∧ boardValid b s = true

theorem marked_graph (b : Board) (marks : List Nat) (s : List Bool) :
    ValidMarked b marks s ↔
      s.length = b.edgeCount ∧ graphAccept b.edgeCount b.vertices
        (boardRules b.vertices b.clues) (parseMarks marks) s = true := by
  simp [ValidMarked,graphAccept_board]

theorem subset_rulesValid {s : List Bool} {allRules rs : List Rule} {p : List Lit}
    (h : rulesValid allRules p s = true) (hsub : rs ⊆ allRules) :
    rulesValid rs p s = true := by
  obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨hp,List.all_eq_true.mpr
    (fun r hm => List.all_eq_true.mp hr r (hsub hm))⟩

theorem local_board_sound {b : Board} {marks : List Nat} {s : List Bool}
    {rs : List Rule} {i : Nat} {v : Bool}
    (hv : ValidMarked b marks s) (hsub : rs ⊆ boardRules b.vertices b.clues)
    (hc : checkLocal b.edgeCount rs (parseMarks marks) i v = true) : value s i = v := by
  obtain ⟨hl,hg⟩ := (marked_graph b marks s).1 hv
  exact checkLocal_sound hl (subset_rulesValid (Bool.and_eq_true_iff.mp hg).1 hsub) hc

theorem localPattern_board_sound {b : Board} {marks : List Nat} {s : List Bool}
    {ids counts : List Nat} {i : Nat} {v : Bool}
    (hv : ValidMarked b marks s) (hr : (ids,counts) ∈ boardRules b.vertices b.clues)
    (hc : localPatternFlat ids counts marks i v = true) : value s i = v := by
  obtain ⟨_,hg⟩ := (marked_graph b marks s).1 hv
  obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1
  exact localPatternFlat_sound (List.all_eq_true.mp hp) (List.all_eq_true.mp hs _ hr) hc

theorem chain_board_sound {b : Board} {marks : List Nat} {s : List Bool} {i : Nat} {v : Bool}
    (hv : ValidMarked b marks s)
    (hc : checkChain b.edgeCount (boardRules b.vertices b.clues) (parseMarks marks) i v = true) :
    value s i = v :=
  checkChain_sound (Bool.and_eq_true_iff.mp ((marked_graph b marks s).1 hv).2).1 hc

theorem cut_board_sound {b : Board} {marks : List Nat} {s side : List Bool} {i : Nat} {v : Bool}
    (hv : ValidMarked b marks s)
    (hc : cutFlat b.edgeCount b.vertices marks side i v = true) : value s i = v :=
  checkCut_sound ((marked_graph b marks s).1 hv).2 hc

theorem exhaustive_board_sound {b : Board} {marks : List Nat} {s : List Bool} {i : Nat} {v : Bool}
    (hv : ValidMarked b marks s)
    (hc : checkGraph b.edgeCount b.vertices (boardRules b.vertices b.clues)
      (parseMarks marks) i v = true) : value s i = v :=
  checkGraph_sound ((marked_graph b marks s).1 hv).1 ((marked_graph b marks s).1 hv).2 hc

/-- The browser's search certificate classifies the entire marked board. -/
theorem certificate_board {b : Board} {marks : List Nat} {answers : List (List Bool)}
    {cert : List (List Nat)}
    (h : certificate b.edgeCount b.vertices (boardRules b.vertices b.clues)
      (parseMarks marks) answers cert = true) :
    (∀ s ∈ answers, ValidMarked b marks s) ∧
    ((answers.length = 2 ∧ answers[0]? ≠ answers[1]?) ∨
      (answers.length ≤ 1 ∧ ∀ s, ValidMarked b marks s → s ∈ answers)) := by
  obtain ⟨hs,hc⟩ := certificate_sound h
  constructor
  · intro s hm
    exact (marked_graph b marks s).2 (hs s hm)
  · rcases hc with hm | ⟨hl,hall⟩
    · exact Or.inl hm
    · exact Or.inr ⟨hl,fun s hv => hall s ((marked_graph b marks s).1 hv).1 ((marked_graph b marks s).1 hv).2⟩

theorem certificate_none_board {b : Board} {marks : List Nat} {cert : List (List Nat)}
    (h : certificate b.edgeCount b.vertices (boardRules b.vertices b.clues)
      (parseMarks marks) [] cert = true) : ¬ ∃ s, ValidMarked b marks s := by
  obtain ⟨_,hc⟩ := certificate_board h
  rcases hc with hm | ⟨_,hall⟩
  · simp at hm
  · intro ⟨s,hs⟩
    have hh := hall s hs
    simp at hh

theorem certificate_unique_board {b : Board} {marks : List Nat} {s : List Bool}
    {cert : List (List Nat)}
    (h : certificate b.edgeCount b.vertices (boardRules b.vertices b.clues)
      (parseMarks marks) [s] cert = true) :
    ValidMarked b marks s ∧ ∀ t, ValidMarked b marks t → t = s := by
  obtain ⟨hs,hc⟩ := certificate_board h
  refine ⟨hs s (by simp),?_⟩
  rcases hc with hm | ⟨_,hall⟩
  · simp at hm
  · intro t ht
    simpa using hall t ht

theorem certificate_multiple_board {b : Board} {marks : List Nat} {s t : List Bool}
    {cert : List (List Nat)}
    (h : certificate b.edgeCount b.vertices (boardRules b.vertices b.clues)
      (parseMarks marks) [s,t] cert = true) :
    ValidMarked b marks s ∧ ValidMarked b marks t ∧ s ≠ t := by
  obtain ⟨hs,hc⟩ := certificate_board h
  refine ⟨hs s (by simp),hs t (by simp),?_⟩
  rcases hc with hm | ⟨hl,_⟩
  · simpa using hm.2
  · simp at hl

theorem flat_certificate_classifies {n : Nat} {vs : List (List Nat)}
    {ids : List (List Nat)} {nums marks : List Nat} {answers : List (List Bool)}
    {cert : List (List Nat)} (h : certificateFlat n vs ids nums marks answers cert = true) :
    (∀ s ∈ answers, ValidMarked ⟨n,vs,ids.zip nums⟩ marks s) ∧
    ((answers.length = 2 ∧ answers[0]? ≠ answers[1]?) ∨
      (answers.length ≤ 1 ∧ ∀ s, ValidMarked ⟨n,vs,ids.zip nums⟩ marks s → s ∈ answers)) :=
  certificate_board h

theorem flat_refutation_board {n : Nat} {vs : List (List Nat)} {ids : List (List Nat)}
    {nums marks : List Nat} {s : List Bool} {i : Nat} {v : Bool} {cert : List (List Nat)}
    (hv : ValidMarked ⟨n,vs,ids.zip nums⟩ marks s)
    (hc : refuteFlat n vs ids nums marks i v cert = true) : value s i = v :=
  refuteFlat_sound ((marked_graph _ marks s).1 hv).1 ((marked_graph _ marks s).1 hv).2 hc

theorem flat_local_board {b : Board} {marks : List Nat} {ids counts : List (List Nat)}
    {s : List Bool} {i : Nat} {v : Bool}
    (hv : ValidMarked b marks s) (hsub : ids.zip counts ⊆ boardRules b.vertices b.clues)
    (hc : localFlat b.edgeCount ids counts marks i v = true) : value s i = v :=
  local_board_sound hv hsub hc

#print axioms solveTwo_none_iff
#print axioms solveTwo_single_iff
#print axioms solveTwo_multiple_sound
#print axioms connected_iff_graphConnected
#print axioms flat_certificate_classifies
#print axioms localPattern_board_sound
#print axioms flat_local_board
#print axioms chain_board_sound
#print axioms cut_board_sound
#print axioms flat_refutation_board

theorem parity_board_sound {b : Board} {marks : List Nat} {chosen : List (List Nat)}
    {s : List Bool} {i : Nat} {v : Bool} (hv : ValidMarked b marks s)
    (hc : parityFlat b.vertices chosen marks i v = true) : value s i = v := by
  obtain ⟨_,hg⟩ := (marked_graph b marks s).1 hv
  obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1
  apply parityFlat_sound _ (List.all_eq_true.mp hp) hc
  intro ids hi
  apply List.all_eq_true.mp hr
  apply List.mem_append.mpr
  exact Or.inl (List.mem_map.mpr ⟨ids,hi,rfl⟩)

#print axioms parity_board_sound

theorem sector_board_sound {n : Nat} {vs ids factIds factCounts premises : List (List Nat)}
    {nums marks finalRules : List Nat} {s : List Bool} {i : Nat} {v : Bool}
    (hv : ValidMarked ⟨n,vs,ids.zip nums⟩ marks s)
    (hc : sectorFlat n vs ids nums marks factIds factCounts premises finalRules i v = true) :
    value s i = v := by
  obtain ⟨hl,hg⟩ := (marked_graph _ marks s).1 hv
  exact sectorFlat_sound hl (Bool.and_eq_true_iff.mp hg).1 hc

theorem colorCount_board_sound {n : Nat} {vs ids pairs : List (List Nat)}
    {nums marks : List Nat} {bits : List Bool} {cuts : List (List (List Nat))}
    {clue i : Nat} {v : Bool} {s : List Bool}
    (hv : ValidMarked ⟨n,vs,ids.zip nums⟩ marks s)
    (hc : colorCountFlat n vs ids nums marks pairs bits cuts clue i v = true) :
    value s i = v := by
  obtain ⟨hl,hg⟩ := (marked_graph _ marks s).1 hv
  exact colorCountFlat_sound hl (Bool.and_eq_true_iff.mp hg).1 hc

#print axioms sector_board_sound
#print axioms colorCount_board_sound
end Slitherlink.Verified
