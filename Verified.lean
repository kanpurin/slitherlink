import Slitherlink

namespace Slitherlink.Verified

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Formula := List Clause

def value (s : List Bool) (i : Nat) : Bool := s[i]?.getD false
def holds (s : List Bool) (l : Lit) : Bool := value s l.1 == l.2
def sat (s : List Bool) (f : Formula) : Bool := f.all (fun c => c.any (holds s))
def agrees (s : List Bool) (p : List Lit) : Prop := ∀ l ∈ p, holds s l = true

def opposite (l : Lit) : Lit := (l.1, !l.2)
def reduce (f : Formula) (l : Lit) : Formula :=
  (f.filter (fun c => !c.contains l)).map (fun c => c.filter (· != opposite l))

theorem opposite_false {s : List Bool} {l : Lit} (h : holds s l = true) :
    holds s (opposite l) = false := by
  rcases l with ⟨i,b⟩
  cases b <;> cases hv : value s i <;> simp_all [holds, opposite]

theorem reduce_sat {s : List Bool} {f : Formula} {l : Lit}
    (hs : sat s f = true) (hl : holds s l = true) :
    sat s (reduce f l) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hc
  have hmem : old ∈ f := (List.mem_filter.mp hold).1
  obtain ⟨k, hk, htrue⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs old hmem)
  have hne : k ≠ opposite l := by
    intro he
    subst k
    rw [opposite_false hl] at htrue
    contradiction
  exact List.any_eq_true.mpr ⟨k, List.mem_filter.mpr ⟨hk, by simp [hne]⟩, htrue⟩

def lookup (p : List Lit) (i : Nat) : Bool :=
  match p with
  | [] => false
  | l :: ls => if l.1 == i then l.2 else lookup ls i

theorem lookup_agrees {p : List Lit} {s : List Bool} (ha : agrees s p)
    {i : Nat} (hc : ∃ b, (i,b) ∈ p) : lookup p i = value s i := by
  induction p with
  | nil => simp at hc
  | cons l ls ih =>
    by_cases h : l.1 = i
    · have hv := ha l (by simp)
      simp [lookup,h]
      simpa [h] using (beq_iff_eq.mp hv).symm
    · have htail : agrees s ls := fun k hk => ha k (by simp [hk])
      have hcov : ∃ b, (i,b) ∈ ls := by
        obtain ⟨b,hb⟩ := hc
        rcases List.mem_cons.mp hb with he | he
        · cases he
          exact False.elim (h rfl)
        · exact ⟨b,he⟩
      simpa [lookup,h] using ih htail hcov

def decode (n : Nat) (p : List Lit) : List Bool :=
  (List.range n).map (lookup p)

def Covers (n : Nat) (todo : List Nat) (p : List Lit) : Prop :=
  ∀ i, i < n → i ∈ todo ∨ ∃ b, (i,b) ∈ p

theorem decode_eq {n : Nat} {s : List Bool} {p : List Lit}
    (hlen : s.length = n) (ha : agrees s p)
    (hc : Covers n [] p) : decode n p = s := by
  apply List.ext_getElem
  · simp [decode,hlen]
  · intro i hi hj
    have hin : i < n := by simpa [decode] using hi
    have hcov := (hc i hin).resolve_left (by simp)
    simpa [decode,value,List.getElem?_eq_getElem hj] using lookup_agrees ha hcov

def choose (head : Nat) (tail : List Nat) (f : Formula) : Nat :=
  match f.find? (fun c => c.length == 1) <|> f.head? with
  | some (l :: _) => if (head :: tail).contains l.1 then l.1 else head
  | _ => head

theorem choose_mem (head : Nat) (tail : List Nat) (f : Formula) :
    choose head tail f ∈ head :: tail := by
  unfold choose
  split
  · split
    · simpa using ‹(head :: tail).contains _ = true›
    · simp
  · simp

def find (n : Nat) (accept : List Bool → Bool) : Nat → List Nat → Formula → List Lit → Option (List Bool)
  | 0, [], f, p =>
      if f.any List.isEmpty then none else
      let s := decode n p
      if accept s then some s else none
  | 0, _ :: _, _, _ => none
  | _fuel+1, [], f, p =>
      if f.any List.isEmpty then none else
      let s := decode n p
      if accept s then some s else none
  | fuel+1, head :: tail, f, p =>
      if f.any List.isEmpty then none else
      let i := choose head tail f
      let rest := (head :: tail).erase i
      match find n accept fuel rest (reduce f (i,true)) ((i,true)::p) with
      | some s => some s
      | none => find n accept fuel rest (reduce f (i,false)) ((i,false)::p)

theorem find_sound {n : Nat} {accept : List Bool → Bool} {fuel : Nat}
    {todo : List Nat} {f : Formula} {p : List Lit} {s : List Bool}
    (h : find n accept fuel todo f p = some s) :
    s.length = n ∧ accept s = true := by
  induction fuel generalizing todo f p with
  | zero =>
    cases todo <;> simp [find] at h
    obtain ⟨_, ha, rfl⟩ := h
    exact ⟨by simp [decode], ha⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      simp [find] at h
      obtain ⟨_, ha, rfl⟩ := h
      exact ⟨by simp [decode], ha⟩
    | cons head tail =>
      simp [find] at h
      split at h
      · rename_i t ht
        obtain rfl := Option.some.inj h.2
        exact ih ht
      · exact ih h.2
theorem sat_no_empty {s : List Bool} {f : Formula} (h : sat s f = true) :
    f.any List.isEmpty = false := by
  cases he : f.any List.isEmpty
  · rfl
  · obtain ⟨c,hc,hempty⟩ := List.any_eq_true.mp he
    have hv := List.all_eq_true.mp h c hc
    cases c <;> simp_all

theorem find_complete {n : Nat} {accept : List Bool → Bool} {fuel : Nat}
    {todo : List Nat} {f : Formula} {p : List Lit} {s : List Bool}
    (hlen : s.length = n) (hv : accept s = true) (hs : sat s f = true)
    (ha : agrees s p) (hc : Covers n todo p) (hf : todo.length ≤ fuel)
    (hn : todo.Nodup) : ∃ t, find n accept fuel todo f p = some t := by
  have hno := sat_no_empty hs
  induction fuel generalizing todo f p with
  | zero =>
    cases todo with
    | nil => exact ⟨s, by simp [find,hno,decode_eq hlen ha hc,hv]⟩
    | cons a as => simp at hf
  | succ fuel ih =>
    cases todo with
    | nil => exact ⟨s, by simp [find,hno,decode_eq hlen ha hc,hv]⟩
    | cons head tail =>
      let i := choose head tail f
      let rest := (head :: tail).erase i
      have hm : i ∈ head :: tail := choose_mem head tail f
      have hlenRest : rest.length ≤ fuel := by
        have he := List.length_erase_of_mem hm
        simp [rest,he] at *
        omega
      have hnd : rest.Nodup := hn.erase i
      let b := value s i
      have hb : holds s (i,b) = true := by simp [holds,b]
      have hnew : agrees s ((i,b)::p) := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | ht
        · exact hb
        · exact ha l ht
      have hcov : Covers n rest ((i,b)::p) := by
        intro j hj
        rcases hc j hj with htodo | ⟨v,hv⟩
        · by_cases he : j = i
          · subst j
            exact Or.inr ⟨b, by simp⟩
          · exact Or.inl (List.mem_erase_of_ne he |>.mpr htodo)
        · exact Or.inr ⟨v, by simp [hv]⟩
      have hsat := reduce_sat hs hb
      obtain ⟨t,ht⟩ := ih hsat hnew hcov hlenRest hnd (sat_no_empty hsat)
      cases hval : b
      · cases hfirst : find n accept fuel rest (reduce f (i,true)) ((i,true)::p) with
        | none => exact ⟨t, by simpa [find,hno,i,rest,hfirst,hval] using ht⟩
        | some u => exact ⟨u, by simp [find,hno,i,rest,hfirst]⟩
      · have htTrue : find n accept fuel rest (reduce f (i,true)) ((i,true)::p) = some t := by simpa [hval] using ht
        simp [i,rest] at htTrue
        exact ⟨t, by simp [find,hno,htTrue]⟩

def first (n : Nat) (formula : Formula) (accept : List Bool → Bool) :=
  find n accept n (List.range n) formula []

theorem first_sound {n : Nat} {formula : Formula} {accept : List Bool → Bool}
    {s : List Bool} (h : first n formula accept = some s) :
    s.length = n ∧ accept s = true := find_sound h

theorem first_complete {n : Nat} {formula : Formula} {accept : List Bool → Bool}
    {s : List Bool} (hlen : s.length = n) (hs : sat s formula = true)
    (hv : accept s = true) : ∃ t, first n formula accept = some t := by
  apply find_complete hlen hv hs
  · simp [agrees]
  · simp [Covers]
  · simp
  · exact List.nodup_range


abbrev Rule := List Nat × List Nat

def bits (s : List Bool) (ids : List Nat) := ids.map (value s)
def number (bs : List Bool) := (bs.filter id).length
def ruleValid (s : List Bool) (r : Rule) : Bool :=
  r.2.contains (number (bits s r.1))

def forbidden : List Nat → List Bool → Clause
  | i::is, b::bs => (i,!b) :: forbidden is bs
  | _, _ => []

theorem forbidden_false {s : List Bool} {ids : List Nat} {bs : List Bool}
    (hlen : bs.length = ids.length)
    (h : (forbidden ids bs).any (holds s) = false) :
    bs = bits s ids := by
  induction ids generalizing bs with
  | nil => simpa [bits] using hlen
  | cons i ids ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rw [forbidden,List.any_cons, Bool.or_eq_false_iff] at h
      have hv : value s i = b := by
        cases b <;> cases he : value s i <;> simp_all [holds]
      have ht := ih (by simpa using hlen) h.2
      simp [bits,hv,ht]

def ruleFormula (r : Rule) : Formula :=
  ((assignments r.1.length).filter (fun bs => !r.2.contains (number bs))).map
    (forbidden r.1)

theorem ruleFormula_sat {s : List Bool} {r : Rule} (h : ruleValid s r = true) :
    sat s (ruleFormula r) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hlen,hbad⟩ := List.mem_filter.mp hbs
  cases he : (forbidden r.1 bs).any (holds s)
  · have eq := forbidden_false ((assignments_spec ..).1 hlen) he
    subst bs
    simp_all [ruleValid]
  · rfl

def rulesFormula (rs : List Rule) : Formula := rs.flatMap ruleFormula
def marksFormula (p : List Lit) : Formula := p.map (fun l => [l])

def formula (rs : List Rule) (p : List Lit) : Formula :=
  marksFormula p ++ rulesFormula rs

def rulesValid (rs : List Rule) (p : List Lit) (s : List Bool) : Bool :=
  p.all (holds s) && rs.all (ruleValid s)

theorem formula_sat {s : List Bool} {rs : List Rule} {p : List Lit}
    (h : rulesValid rs p s = true) : sat s (formula rs p) = true := by
  obtain ⟨hm,hr⟩ := Bool.and_eq_true_iff.mp h
  apply List.all_eq_true.mpr
  intro c hc
  rcases List.mem_append.mp hc with hmark | hrule
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hmark
    simpa using List.all_eq_true.mp hm l hl
  · obtain ⟨r,hrm,hcm⟩ := List.mem_flatMap.mp hrule
    exact List.all_eq_true.mp (ruleFormula_sat (List.all_eq_true.mp hr r hrm)) c hcm

def boardRules (vertices : List (List Nat)) (clues : List (List Nat × Nat)) : List Rule :=
  vertices.map (fun es => (es,[0,2])) ++ clues.map (fun (es,n) => (es,[n]))

def graphAccept (n : Nat) (vertices : List (List Nat)) (rs : List Rule)
    (p : List Lit) (s : List Bool) : Bool :=
  rulesValid rs p s && connected ⟨n,vertices,[]⟩ s

def solveOne (n : Nat) (vertices : List (List Nat)) (rs : List Rule)
    (p : List Lit) (excluded : Option (List Bool)) : Option (List Bool) :=
  first n (formula rs p) (fun s => graphAccept n vertices rs p s && some s != excluded)

theorem solveOne_sound {n : Nat} {vertices : List (List Nat)} {rs : List Rule}
    {p : List Lit} {excluded : Option (List Bool)} {s : List Bool}
    (h : solveOne n vertices rs p excluded = some s) :
    s.length = n ∧ graphAccept n vertices rs p s = true ∧ some s ≠ excluded := by
  obtain ⟨hl,ha⟩ := first_sound h
  have ⟨hv,he⟩ := Bool.and_eq_true_iff.mp ha
  exact ⟨hl,hv,by simpa using he⟩

theorem solveOne_complete {n : Nat} {vertices : List (List Nat)} {rs : List Rule}
    {p : List Lit} {excluded : Option (List Bool)} {s : List Bool}
    (hl : s.length = n) (hv : graphAccept n vertices rs p s = true)
    (he : some s ≠ excluded) :
    ∃ t, solveOne n vertices rs p excluded = some t := by
  have hr := (Bool.and_eq_true_iff.mp hv).1
  exact first_complete hl (formula_sat hr) (by simp [hv,he])

def solveTwo (n : Nat) (vertices : List (List Nat)) (rs : List Rule)
    (p : List Lit) : List (List Bool) :=
  match solveOne n vertices rs p none with
  | none => []
  | some s =>
    match solveOne n vertices rs p (some s) with
    | none => [s]
    | some t => [s,t]

theorem solveTwo_none_iff (n : Nat) (vs : List (List Nat)) (rs : List Rule) (p : List Lit) :
    solveTwo n vs rs p = [] ↔
    ¬ ∃ s, s.length = n ∧ graphAccept n vs rs p s = true := by
  unfold solveTwo
  split <;> rename_i h
  · constructor
    · intro _ hex
      obtain ⟨s,hl,hv⟩ := hex
      obtain ⟨t,ht⟩ := solveOne_complete (excluded:=none) hl hv (by simp)
      simp [h] at ht
    · intro _
      rfl
  · rename_i s h
    have hv := solveOne_sound h
    split <;> simp_all <;> exact ⟨_,hv⟩

theorem solveTwo_single_iff (n : Nat) (vs : List (List Nat)) (rs : List Rule) (p : List Lit)
    (s : List Bool) :
    solveTwo n vs rs p = [s] ↔ s.length = n ∧ graphAccept n vs rs p s = true ∧
      ∀ t, t.length = n → graphAccept n vs rs p t = true → t = s := by
  unfold solveTwo
  cases h : solveOne n vs rs p none with
  | none =>
    simp
    intro hl hv
    obtain ⟨t,ht⟩ := solveOne_complete (excluded:=none) hl hv (by simp)
    simp [h] at ht
  | some a =>
    obtain ⟨ha,va,_⟩ := solveOne_sound h
    cases hh : solveOne n vs rs p (some a) with
    | none =>
      simp only [hh,List.cons.injEq,and_true]
      constructor
      · intro eq
        subst a
        refine ⟨ha,va,?_⟩
        intro t hl hv
        by_cases he : t = s
        · exact he
        · obtain ⟨u,hu⟩ := solveOne_complete (excluded:=some s) hl hv (by simpa using he)
          simp [hh] at hu
      · intro ⟨_,_,hu⟩
        exact hu a ha va
    | some b =>
      obtain ⟨hb,vb,hd⟩ := solveOne_sound hh
      simp only [hh,List.cons.injEq,List.cons_ne_nil,and_false,false_iff]
      intro hu
      exact hd (by simp [hu.2.2 a ha va,hu.2.2 b hb vb])
theorem solveTwo_multiple_sound {n : Nat} {vs : List (List Nat)} {rs : List Rule}
    {p : List Lit} {s t : List Bool}
    (h : solveTwo n vs rs p = [s,t]) :
    s ≠ t ∧ s.length = n ∧ t.length = n ∧
      graphAccept n vs rs p s = true ∧ graphAccept n vs rs p t = true := by
  unfold solveTwo at h
  cases ha : solveOne n vs rs p none with
  | none => simp [ha] at h
  | some a =>
    cases hb : solveOne n vs rs p (some a) with
    | none => simp [ha,hb] at h
    | some b =>
      simp [ha,hb] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨hs,vs,_⟩ := solveOne_sound ha
      obtain ⟨ht,vt,hd⟩ := solveOne_sound hb
      exact ⟨Ne.symm (by simpa using hd),hs,ht,vs,vt⟩

def trial (p : List Lit) (i : Nat) (v : Bool) : List Lit := (i,!v)::p

def checkLocal (n : Nat) (rs : List Rule) (p : List Lit) (i : Nat) (v : Bool) : Bool :=
  (first n (formula rs (trial p i v)) (rulesValid rs (trial p i v))).isNone

theorem trial_valid {s : List Bool} {rs : List Rule} {p : List Lit} {i : Nat} {v : Bool}
    (h : rulesValid rs p s = true) (he : value s i ≠ v) :
    rulesValid rs (trial p i v) s = true := by
  cases v <;> cases hv : value s i <;> simp_all [rulesValid,trial,holds]

theorem checkLocal_sound {n : Nat} {rs : List Rule} {p : List Lit} {i : Nat} {v : Bool}
    {s : List Bool} (hl : s.length = n) (hv : rulesValid rs p s = true)
    (hc : checkLocal n rs p i v = true) : value s i = v := by
  by_cases he : value s i = v
  · exact he
  · have ht := trial_valid hv he
    obtain ⟨t,hs⟩ := first_complete hl (formula_sat ht) ht
    simp [checkLocal,hs] at hc

def unitRefute : Nat → Formula → Bool
  | 0, f => f.any List.isEmpty
  | n+1, f =>
    if f.any List.isEmpty then true else
    match f.find? (fun c => c.length == 1) with
    | some (l::[]) => unitRefute n (reduce f l)
    | _ => false

theorem unitRefute_sound {n : Nat} {f : Formula} {s : List Bool}
    (hs : sat s f = true) : unitRefute n f = false := by
  induction n generalizing f with
  | zero => exact sat_no_empty hs
  | succ n ih =>
    simp [unitRefute,sat_no_empty hs]
    split
    · rename_i l he
      have hm : [l] ∈ f := List.mem_of_find?_eq_some he
      have ht : holds s l = true := by simpa using List.all_eq_true.mp hs [l] hm
      exact ih (reduce_sat hs ht)
    · rfl

def checkChain (n : Nat) (rs : List Rule) (p : List Lit) (i : Nat) (v : Bool) : Bool :=
  unitRefute (n+1) (formula rs (trial p i v))

theorem checkChain_sound {n : Nat} {rs : List Rule} {p : List Lit} {i : Nat} {v : Bool}
    {s : List Bool} (hv : rulesValid rs p s = true)
    (hc : checkChain n rs p i v = true) : value s i = v := by
  by_cases he : value s i = v
  · exact he
  · have ht := unitRefute_sound (n:=n+1) (formula_sat (trial_valid hv he))
    simp [checkChain,ht] at hc

def checkGraph (n : Nat) (vs : List (List Nat)) (rs : List Rule) (p : List Lit)
    (i : Nat) (v : Bool) : Bool :=
  (solveOne n vs rs (trial p i v) none).isNone

theorem checkGraph_sound {n : Nat} {vs : List (List Nat)} {rs : List Rule} {p : List Lit}
    {s : List Bool} {i : Nat} {v : Bool}
    (hl : s.length = n) (hv : graphAccept n vs rs p s = true)
    (hc : checkGraph n vs rs p i v = true) : value s i = v := by
  by_cases he : value s i = v
  · exact he
  · obtain ⟨hr,hconn⟩ := Bool.and_eq_true_iff.mp hv
    have htrial : graphAccept n vs rs (trial p i v) s = true :=
      Bool.and_eq_true_iff.mpr ⟨trial_valid hr he,hconn⟩
    obtain ⟨t,ht⟩ := solveOne_complete (excluded:=none) hl htrial (by simp)
    simp [checkGraph,ht] at hc

-- Array/list boundary: 0 unknown, 1 excluded, 2 placed.
def parseMarks (marks : List Nat) : List Lit :=
  (List.range marks.length).filterMap (fun i =>
    match marks[i]? with
    | some 1 => some (i,false)
    | some 2 => some (i,true)
    | _ => none)

def solveFlat (n : Nat) (vs : List (List Nat)) (ids : List (List Nat))
    (nums : List Nat) (marks : List Nat) (limit : Nat) : List (List Bool) :=
  let rs := boardRules vs (ids.zip nums)
  let p := parseMarks marks
  if limit == 1 then
    match solveOne n vs rs p none with
    | none => []
    | some s => [s]
  else solveTwo n vs rs p

def localFlat (n : Nat) (ids : List (List Nat)) (counts : List (List Nat))
    (marks : List Nat) (i : Nat) (v : Bool) : Bool :=
  checkLocal n (ids.zip counts) (parseMarks marks) i v

def chainFlat (n : Nat) (vs : List (List Nat)) (ids : List (List Nat))
    (nums : List Nat) (marks : List Nat) (i : Nat) (v : Bool) : Bool :=
  checkChain n (boardRules vs (ids.zip nums)) (parseMarks marks) i v

def graphFlat (n : Nat) (vs : List (List Nat)) (ids : List (List Nat))
    (nums : List Nat) (marks : List Nat) (i : Nat) (v : Bool) : Bool :=
  checkGraph n vs (boardRules vs (ids.zip nums)) (parseMarks marks) i v

/-- A certified connectivity cut separates two required lines. -/
def SideClosed (b : Board) (s : List Bool) (side : Nat → Bool) : Prop :=
  ∀ ids ∈ b.vertices, ∀ i ∈ ids, ∀ j ∈ ids,
    selected s i = true → selected s j = true → side i = side j

def ReachSide (s : List Bool) (side : Nat → Bool) (tag : Bool) (reached : List Nat) : Prop :=
  ∀ i ∈ reached, selected s i = true ∧ side i = tag

theorem expand_side {b : Board} {s : List Bool} {side : Nat → Bool} {tag : Bool}
    {reached : List Nat} (hc : SideClosed b s side) (hr : ReachSide s side tag reached) :
    ReachSide s side tag (expand b s reached) := by
  intro i hi
  rcases List.mem_append.mp hi with hold | hnew
  · exact hr i hold
  · obtain ⟨_,hf⟩ := List.mem_filter.mp hnew
    obtain ⟨hsel,hnear⟩ := Bool.and_eq_true_iff.mp hf
    obtain ⟨hsel,_⟩ := Bool.and_eq_true_iff.mp hsel
    obtain ⟨ids,hids,hv⟩ := List.any_eq_true.mp hnear
    obtain ⟨hi,hn⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨j,hj,hreach⟩ := List.any_eq_true.mp hn
    have hji := hr j (by simpa using hreach)
    exact ⟨hsel,(hc ids hids i (by simpa using hi) j hj hsel hji.1).trans hji.2⟩

theorem flood_side {b : Board} {s : List Bool} {side : Nat → Bool} {tag : Bool}
    (hc : SideClosed b s side) (n : Nat) {reached : List Nat}
    (hr : ReachSide s side tag reached) : ReachSide s side tag (flood b s n reached) := by
  induction n generalizing reached with
  | zero => exact hr
  | succ n ih =>
    simp [flood]
    split
    · exact hr
    · exact ih (expand_side hc hr)

theorem connected_same_side {b : Board} {s : List Bool} {side : Nat → Bool}
    (hc : SideClosed b s side) (h : connected b s = true)
    {i j : Nat} (hi : i < b.edgeCount) (hj : j < b.edgeCount)
    (ha : selected s i = true) (hb : selected s j = true) : side i = side j := by
  unfold connected at h
  generalize he : (List.range b.edgeCount).filter (selected s) = active at h
  have ia : i ∈ active := by rw [← he]; simp [hi,ha]
  have ja : j ∈ active := by rw [← he]; simp [hj,hb]
  cases active with
  | nil => simp at ia
  | cons first rest =>
    have hs : selected s first = true := by
      have hm : first ∈ (List.range b.edgeCount).filter (selected s) := by rw [he]; simp
      exact (List.mem_filter.mp hm).2
    have hf := flood_side hc b.edgeCount (reached:=[first]) (tag:=side first)
      (by intro k hk; simp at hk; subst k; exact ⟨hs,rfl⟩)
    have hiReach := List.all_eq_true.mp h i ia
    have hjReach := List.all_eq_true.mp h j ja
    exact (hf i (by simpa using hiReach)).2.trans (hf j (by simpa using hjReach)).2.symm

def possible (p : List Lit) (i : Nat) : Bool := !(p.contains (i,false))
def knownOn (p : List Lit) (i : Nat) : Bool := p.contains (i,true)
def cutCheck (n : Nat) (vs : List (List Nat)) (p : List Lit) (side : List Bool) : Bool :=
  (List.range n).any (fun i => knownOn p i && value side i) &&
  (List.range n).any (fun i => knownOn p i && !value side i) &&
  vs.all (fun ids => ids.all (fun i => ids.all (fun j =>
    !(possible p i && possible p j) || value side i == value side j)))

theorem possible_of_selected {p : List Lit} {s : List Bool} {i : Nat}
    (hp : p.all (holds s) = true) (hs : selected s i = true) : possible p i = true := by
  unfold possible
  cases he : p.contains (i,false)
  · rfl
  · have hv := List.all_eq_true.mp hp (i,false) (by simpa using he)
    have hval : value s i = true := hs
    simp [holds,hval] at hv

theorem cutCheck_sound {n : Nat} {vs : List (List Nat)} {p : List Lit} {side s : List Bool}
    (hp : p.all (holds s) = true) (hc : cutCheck n vs p side = true) :
    connected ⟨n,vs,[]⟩ s = false := by
  unfold cutCheck at hc
  obtain ⟨hab,hclosure⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
  obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp ha
  obtain ⟨j,hj,hjt⟩ := List.any_eq_true.mp hb
  obtain ⟨hii,his⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨hjj,hjs⟩ := Bool.and_eq_true_iff.mp hjt
  have hsi : selected s i = true := by
    have hm := List.all_eq_true.mp hp (i,true) (by simpa [knownOn] using hii)
    simpa [holds,value,selected] using hm
  have hsj : selected s j = true := by
    have hm := List.all_eq_true.mp hp (j,true) (by simpa [knownOn] using hjj)
    simpa [holds,value,selected] using hm
  have hclosed : SideClosed ⟨n,vs,[]⟩ s (value side) := by
    intro ids hids a hma b hmb hsa hsb
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hclosure ids hids) a hma) b hmb
    simpa [possible_of_selected hp hsa,possible_of_selected hp hsb] using h
  cases he : connected ⟨n,vs,[]⟩ s
  · rfl
  · have eq := connected_same_side hclosed he (List.mem_range.mp hi) (List.mem_range.mp hj) hsi hsj
    simp_all

def checkCut (n : Nat) (vs : List (List Nat)) (p : List Lit)
    (side : List Bool) (i : Nat) (v : Bool) : Bool :=
  cutCheck n vs (trial p i v) side

theorem checkCut_sound {n : Nat} {vs : List (List Nat)} {rs : List Rule} {p : List Lit}
    {side s : List Bool} {i : Nat} {v : Bool}
    (hv : graphAccept n vs rs p s = true) (hc : checkCut n vs p side i v = true) :
    value s i = v := by
  by_cases he : value s i = v
  · exact he
  · obtain ⟨hr,hconn⟩ := Bool.and_eq_true_iff.mp hv
    have h := cutCheck_sound (Bool.and_eq_true_iff.mp (trial_valid hr he)).1 hc
    simp [hconn] at h

def cutFlat (n : Nat) (vs : List (List Nat)) (marks : List Nat) (side : List Bool)
    (i : Nat) (v : Bool) : Bool :=
  checkCut n vs (parseMarks marks) side i v

def compatible (p : List Lit) (ids : List Nat) (bs : List Bool) : Bool :=
  (ids.zip bs).all (fun l => !p.contains (opposite l))

theorem compatible_actual {s : List Bool} {p : List Lit} (hp : agrees s p)
    (ids : List Nat) : compatible p ids (bits s ids) = true := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have h : !p.contains (opposite (i,value s i)) = true := by
      cases he : p.contains (opposite (i,value s i))
      · rfl
      · have hm := hp _ (by simpa using he)
        have hv : holds s (i,value s i) = true := by simp [holds]
        rw [opposite_false hv] at hm
        contradiction
    simp [compatible,bits] at *
    exact ⟨h,ih⟩

def rulePossible (r : Rule) (p : List Lit) : Bool :=
  (assignments r.1.length).any (fun bs => r.2.contains (number bs) && compatible p r.1 bs)

theorem rulePossible_sound {s : List Bool} {r : Rule} {p : List Lit}
    (hv : ruleValid s r = true) (hp : agrees s p) : rulePossible r p = true := by
  apply List.any_eq_true.mpr
  refine ⟨bits s r.1,(assignments_spec ..).2 (by simp [bits]),?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨hv,compatible_actual hp r.1⟩

def localImpossible (rs : List Rule) (r : Nat) (p : List Lit) : Bool :=
  match rs[r]? with
  | none => false
  | some rule => !rulePossible rule p

theorem localImpossible_sound {s : List Bool} {rs : List Rule} {p : List Lit} {r : Nat}
    (hv : rs.all (ruleValid s) = true) (hp : agrees s p) :
    localImpossible rs r p = false := by
  unfold localImpossible
  split
  · rfl
  · rename_i rule he
    have hm := List.mem_of_getElem? he
    simp [rulePossible_sound (List.all_eq_true.mp hv rule hm) hp]

theorem agrees_cons {s : List Bool} {p : List Lit} {l : Lit}
    (hp : agrees s p) (hl : holds s l = true) : agrees s (l::p) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact hl
  · exact hp k hk

def cutReady (n : Nat) (vs : List (List Nat)) (p : List Lit) (side : List Bool) : Bool :=
  (List.range n).any (fun i => knownOn p i && value side i) &&
  vs.all (fun ids => ids.all (fun i => ids.all (fun j =>
    !(possible p i && possible p j) || value side i == value side j)))

def fillOutside (n : Nat) (side : List Bool) (p : List Lit) : List Lit :=
  ((List.range n).filter (fun i => !value side i)).map (fun i => (i,false)) ++ p

theorem fillOutside_sound {n : Nat} {vs : List (List Nat)} {rs : List Rule}
    {p : List Lit} {side s : List Bool}
    (hv : graphAccept n vs rs p s = true)
    (hc : cutReady n vs p side = true) : agrees s (fillOutside n side p) := by
  obtain ⟨hrr,hconn⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hp,_⟩ := Bool.and_eq_true_iff.mp hrr
  obtain ⟨ha,hclosure⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp ha
  obtain ⟨hii,his⟩ := Bool.and_eq_true_iff.mp hit
  have hsi : selected s i = true := by
    have hm := List.all_eq_true.mp hp (i,true) (by simpa [knownOn] using hii)
    simpa [holds,value,selected] using hm
  have hclosed : SideClosed ⟨n,vs,[]⟩ s (value side) := by
    intro ids hids a hma b hmb hsa hsb
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hclosure ids hids) a hma) b hmb
    simpa [possible_of_selected hp hsa,possible_of_selected hp hsb] using h
  intro l hl
  rcases List.mem_append.mp hl with hnew | hold
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hnew
    obtain ⟨hjn,hjSide⟩ := List.mem_filter.mp hj
    have hjnot : value side j = false := by simpa using hjSide
    cases hs : value s j
    · simp [holds,hs]
    · have eq := connected_same_side hclosed hconn (List.mem_range.mp hi) (List.mem_range.mp hjn) hsi (show selected s j = true from hs)
      simp_all
  · exact List.all_eq_true.mp hp l hold

def covered (n : Nat) (p : List Lit) : Bool :=
  (List.range n).all (fun i => p.contains (i,false) || p.contains (i,true))

theorem covered_decode {n : Nat} {p : List Lit} {s : List Bool}
    (hl : s.length = n) (hp : agrees s p) (hc : covered n p = true) : decode n p = s := by
  apply decode_eq hl hp
  intro i hi
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simp at h
  rcases h with hf | ht
  · exact Or.inr ⟨false,hf⟩
  · exact Or.inr ⟨true,ht⟩

def fullReject (n : Nat) (vs : List (List Nat)) (rs : List Rule)
    (p : List Lit) (allowed : List (List Bool)) : Bool :=
  covered n p && (!graphAccept n vs rs p (decode n p) || allowed.contains (decode n p))

/-- A preorder refutation certificate. Each command consumes one list entry.
0: local contradiction, 1: forced edge, 2: both branches,
3: complete leaf, 4: connectivity cut, 5: fill outside a closed component. -/
def verifyProof (n : Nat) (vs : List (List Nat)) (rs : List Rule)
    (allowed : List (List Bool)) : Nat → List Lit → List (List Nat) → Option (List (List Nat))
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, p, cmd::rest =>
    match cmd with
    | [0,r] => if localImpossible rs r p then some rest else none
    | [1,r,i,b] =>
        let v := b == 1
        if localImpossible rs r ((i,!v)::p) then
          verifyProof n vs rs allowed fuel ((i,v)::p) rest
        else none
    | [2,i] =>
        match verifyProof n vs rs allowed fuel ((i,true)::p) rest with
        | none => none
        | some after => verifyProof n vs rs allowed fuel ((i,false)::p) after
    | [3] => if fullReject n vs rs p allowed then some rest else none
    | 4::side => if cutCheck n vs p (side.map (· == 1)) then some rest else none
    | 5::side =>
        let cut := side.map (· == 1)
        if cutReady n vs p cut then verifyProof n vs rs allowed fuel (fillOutside n cut p) rest
        else none
    | _ => none

theorem verifyProof_sound {n : Nat} {vs : List (List Nat)} {rs : List Rule}
    {allowed : List (List Bool)} {fuel : Nat} {p : List Lit} {cert tail : List (List Nat)}
    {s : List Bool} (hlen : s.length = n) (hv : graphAccept n vs rs p s = true)
    (h : verifyProof n vs rs allowed fuel p cert = some tail) : s ∈ allowed := by
  induction fuel generalizing p cert tail with
  | zero => simp [verifyProof] at h
  | succ fuel ih =>
    cases cert with
    | nil => simp [verifyProof] at h
    | cons cmd rest =>
      obtain ⟨hrr,hconn⟩ := Bool.and_eq_true_iff.mp hv
      obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp hrr
      have hpa : agrees s p := List.all_eq_true.mp hp
      have liftGraph : ∀ q, agrees s q → graphAccept n vs rs q s = true :=
        fun q hq => Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr hq,hr⟩,hconn⟩
      simp only [verifyProof] at h
      split at h
      · rename_i r he
        simp [localImpossible_sound hr hpa] at h
      · rename_i _ r i b
        split at h
        · rename_i himp
          let v := b == 1
          have hval : value s i = v := by
            by_cases he : value s i = v
            · exact he
            · have hl : holds s (i,!v) = true := by
                cases hvv : v <;> cases hvi : value s i <;> simp_all [holds]
              have hc := localImpossible_sound (r:=r) hr (agrees_cons hpa hl)
              simp [v,hc] at himp
          have hl : holds s (i,v) = true := by simp [holds,hval]
          exact ih (liftGraph _ (agrees_cons hpa hl)) h
        · contradiction
      · rename_i _ i
        split at h
        · contradiction
        · rename_i after hleft
          cases hval : value s i
          · exact ih (liftGraph _ (agrees_cons hpa (by simp [holds,hval]))) h
          · exact ih (liftGraph _ (agrees_cons hpa (by simp [holds,hval]))) hleft
      · split at h
        · rename_i hreject
          obtain ⟨hcov,hrest⟩ := Bool.and_eq_true_iff.mp hreject
          have he := covered_decode hlen hpa hcov
          simp [fullReject,he,hv] at hreject
          exact hreject.2
        · contradiction
      · rename_i side he
        split at h
        · rename_i hcut
          have hfalse := cutCheck_sound hp hcut
          simp_all
        · contradiction
      · rename_i side he
        split at h
        · rename_i hready
          exact ih (liftGraph _ (fillOutside_sound hv hready)) h
        · contradiction
      · contradiction

def certificate (n : Nat) (vs : List (List Nat)) (rs : List Rule) (p : List Lit)
    (answers : List (List Bool)) (cert : List (List Nat)) : Bool :=
  (answers.all (fun s => s.length == n && graphAccept n vs rs p s)) &&
  (if answers.length == 2 then answers[0]? != answers[1]?
   else if answers.length ≤ 1 then verifyProof n vs rs answers cert.length p cert == some []
   else false)

theorem certificate_sound {n : Nat} {vs : List (List Nat)} {rs : List Rule} {p : List Lit}
    {answers : List (List Bool)} {cert : List (List Nat)}
    (h : certificate n vs rs p answers cert = true) :
    (∀ s ∈ answers, s.length = n ∧ graphAccept n vs rs p s = true) ∧
    ((answers.length = 2 ∧ answers[0]? ≠ answers[1]?) ∨
      (answers.length ≤ 1 ∧ ∀ s, s.length = n → graphAccept n vs rs p s = true → s ∈ answers)) := by
  obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro s hs
    have hh := List.all_eq_true.mp ha s hs
    simpa using hh
  · split at hc
    · have hlen : answers.length = 2 := by simpa using ‹(answers.length == 2) = true›
      exact Or.inl ⟨hlen,by simpa using hc⟩
    · split at hc
      · apply Or.inr
        refine ⟨‹_ ≤ _›,?_⟩
        intro s hl hv
        exact verifyProof_sound hl hv (beq_iff_eq.mp hc)
      · contradiction

def certificateFlat (n : Nat) (vs : List (List Nat)) (ids : List (List Nat))
    (nums : List Nat) (marks : List Nat) (answers : List (List Bool))
    (cert : List (List Nat)) : Bool :=
  certificate n vs (boardRules vs (ids.zip nums)) (parseMarks marks) answers cert

def answerFlat (n : Nat) (vs : List (List Nat)) (ids : List (List Nat))
    (nums : List Nat) (marks : List Nat) (answer : List Bool) : Bool :=
  answer.length == n && graphAccept n vs (boardRules vs (ids.zip nums)) (parseMarks marks) answer

theorem answerFlat_sound {n : Nat} {vs : List (List Nat)} {ids : List (List Nat)}
    {nums marks : List Nat} {answer : List Bool}
    (h : answerFlat n vs ids nums marks answer = true) :
    answer.length = n ∧ graphAccept n vs (boardRules vs (ids.zip nums)) (parseMarks marks) answer = true :=
  by simpa [answerFlat] using h

def localPatternFlat (ids : List Nat) (counts : List Nat) (marks : List Nat)
    (i : Nat) (v : Bool) : Bool :=
  !rulePossible (ids,counts) (trial (parseMarks marks) i v)

theorem localPatternFlat_sound {ids counts marks : List Nat} {s : List Bool} {i : Nat} {v : Bool}
    (hp : agrees s (parseMarks marks)) (hr : ruleValid s (ids,counts) = true)
    (hc : localPatternFlat ids counts marks i v = true) : value s i = v := by
  by_cases he : value s i = v
  · exact he
  · have hl : holds s (i,!v) = true := by
      cases v <;> cases hv : value s i <;> simp_all [holds]
    have hf := rulePossible_sound hr (agrees_cons hp hl)
    simp [localPatternFlat,trial,hf] at hc

def refuteFlat (n : Nat) (vs : List (List Nat)) (ids : List (List Nat))
    (nums : List Nat) (marks : List Nat) (i : Nat) (v : Bool)
    (cert : List (List Nat)) : Bool :=
  verifyProof n vs (boardRules vs (ids.zip nums)) [] cert.length
    (trial (parseMarks marks) i v) cert == some []

theorem refuteFlat_sound {n : Nat} {vs : List (List Nat)} {ids : List (List Nat)}
    {nums marks : List Nat} {s : List Bool} {i : Nat} {v : Bool} {cert : List (List Nat)}
    (hl : s.length = n)
    (hv : graphAccept n vs (boardRules vs (ids.zip nums)) (parseMarks marks) s = true)
    (hc : refuteFlat n vs ids nums marks i v cert = true) : value s i = v := by
  by_cases he : value s i = v
  · exact he
  · obtain ⟨hr,hconn⟩ := Bool.and_eq_true_iff.mp hv
    have htrial := Bool.and_eq_true_iff.mpr ⟨trial_valid hr he,hconn⟩
    have hmem := verifyProof_sound hl htrial (beq_iff_eq.mp hc)
    simp at hmem

/-- Parity of the selected edges of a finite list. -/
def parity (f : Nat → Bool) : List Nat → Bool
  | [] => false
  | i::is => Bool.xor (f i) (parity f is)

def toggle (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::js => if i == j then js else j::toggle i js

def toggleMany : List Nat → List Nat → List Nat
  | [], acc => acc
  | i::is, acc => toggleMany is (toggle i acc)

def parityBoundary : List (List Nat) → List Nat → List Nat
  | [], acc => acc
  | vs::rest, acc => parityBoundary rest (toggleMany vs acc)

theorem parity_toggle (f : Nat → Bool) (i : Nat) (xs : List Nat) :
    parity f (toggle i xs) = Bool.xor (f i) (parity f xs) := by
  induction xs with
  | nil => simp [toggle,parity]
  | cons j js ih =>
    by_cases he : i = j
    · subst j
      simp [toggle,parity]
    · simp [toggle,he,parity,ih]
      cases ha : f i <;> cases hb : f j <;> cases hc : parity f js <;> rfl

theorem parity_toggleMany (f : Nat → Bool) (xs acc : List Nat) :
    parity f (toggleMany xs acc) = Bool.xor (parity f xs) (parity f acc) := by
  induction xs generalizing acc with
  | nil => simp [toggleMany,parity]
  | cons i is ih =>
    simp [toggleMany,ih,parity,parity_toggle]
    cases ha : f i <;> cases hb : parity f is <;> cases hc : parity f acc <;> rfl

theorem parityBoundary_even (f : Nat → Bool) (chosen : List (List Nat)) (acc : List Nat)
    (h : ∀ ids ∈ chosen, parity f ids = false) :
    parity f (parityBoundary chosen acc) = parity f acc := by
  induction chosen generalizing acc with
  | nil => rfl
  | cons ids rest ih =>
    have he := h ids (by simp)
    simp [parityBoundary,ih _ (fun v hv=>h v (by simp [hv])),parity_toggleMany,he]

theorem parity_number (s : List Bool) (ids : List Nat) :
    parity (value s) ids = (number (bits s ids) % 2 == 1) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    cases he : value s i <;> simp [parity,bits,number,he] at *
    · exact ih
    · rw [ih]
      generalize hn : (List.filter id (List.map (value s) ids)).length = n
      cases hn : n % 2 with
      | zero => have h : (n+1)%2=1 := by omega
                simp [h]
      | succ k => have hk : k=0 := by omega
                  subst k
                  have h : (n+1)%2=0 := by omega
                  simp [h]

theorem vertex_parity {s : List Bool} {ids : List Nat}
    (h : ruleValid s (ids,[0,2]) = true) : parity (value s) ids = false := by
  rw [parity_number]
  simp [ruleValid] at h
  rcases h with h | h <;> simp [h]

theorem parity_agrees {s : List Bool} {p : List Lit} (hp : agrees s p)
    (ids : List Nat) (h : ∀ i ∈ ids, ∃ b, (i,b) ∈ p) :
    parity (lookup p) ids = parity (value s) ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have hi := lookup_agrees hp (h i (by simp))
    simp [parity,hi,ih (fun i hi=>h i (by simp [hi]))]

/-- The proposed dual closed path is certified by a symmetric difference of
even-degree vertex boundaries. All other edges of that boundary are known. -/
def parityCheck (vs chosen : List (List Nat)) (p : List Lit) (i : Nat) (v : Bool) : Bool :=
  let boundary := parityBoundary chosen []
  let rest := toggle i boundary
  chosen.all vs.contains && boundary.contains i &&
    rest.all (fun j => p.contains (j,false) || p.contains (j,true)) &&
    (parity (lookup p) rest == v)

theorem parityCheck_sound {vs chosen : List (List Nat)} {p : List Lit} {s : List Bool}
    {i : Nat} {v : Bool}
    (hv : ∀ ids ∈ vs, ruleValid s (ids,[0,2]) = true)
    (hp : agrees s p) (hc : parityCheck vs chosen p i v = true) : value s i = v := by
  unfold parityCheck at hc
  obtain ⟨ha,hvalue⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb,hknown⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hchosen,_⟩ := Bool.and_eq_true_iff.mp hb
  have hpar : parity (value s) (parityBoundary chosen []) = false :=
    parityBoundary_even _ _ [] (fun ids hm => vertex_parity (by
      apply hv ids
      have hmem := List.all_eq_true.mp hchosen ids hm
      simpa using hmem))
  have hcov : ∀ j ∈ toggle i (parityBoundary chosen []), ∃ b, (j,b) ∈ p := by
    intro j hj
    have hh := List.all_eq_true.mp hknown j hj
    simp at hh
    rcases hh with hh | hh
    · exact ⟨false,hh⟩
    · exact ⟨true,hh⟩
  have hagree := parity_agrees hp _ hcov
  rw [parity_toggle (value s) i (parityBoundary chosen []),hpar] at hagree
  exact (by simpa using hagree.symm.trans (beq_iff_eq.mp hvalue))

def parityFlat (vs chosen : List (List Nat)) (marks : List Nat) (i : Nat) (v : Bool) : Bool :=
  parityCheck vs chosen (parseMarks marks) i v

theorem parityFlat_sound {vs chosen : List (List Nat)} {marks : List Nat} {s : List Bool}
    {i : Nat} {v : Bool} (hv : ∀ ids ∈ vs, ruleValid s (ids,[0,2]) = true)
    (hp : agrees s (parseMarks marks)) (hc : parityFlat vs chosen marks i v = true) :
    value s i = v := parityCheck_sound hv hp hc

/-- A sector fact restricts the number of selected edges in a small scope.
The complement of its allowed counts is a finite local contradiction test. -/
def complementRule (r : Rule) : Rule :=
  (r.1, (List.range (r.1.length+1)).filter (fun k => !r.2.contains k))

theorem number_le_length (s : List Bool) (ids : List Nat) :
    number (bits s ids) ≤ ids.length := by
  simpa [number,bits] using List.length_filter_le id (ids.map (value s))

theorem complementRule_true {s : List Bool} {r : Rule} (h : ruleValid s r = false) :
    ruleValid s (complementRule r) = true := by
  have hle := number_le_length s r.1
  simp [ruleValid,complementRule] at *
  exact ⟨by omega,h⟩

def ruleImpCheck (n : Nat) (rs : List Rule) (p : List Lit) (target : Rule) : Bool :=
  let trial := complementRule target :: rs
  (first n (formula trial p) (rulesValid trial p)).isNone

theorem ruleImpCheck_sound {n : Nat} {rs : List Rule} {p : List Lit} {target : Rule}
    {s : List Bool} (hl : s.length = n) (hs : rulesValid rs p s = true)
    (hc : ruleImpCheck n rs p target = true) : ruleValid s target = true := by
  cases h : ruleValid s target
  · have htrial : rulesValid (complementRule target :: rs) p s = true := by
      obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp hs
      simp [rulesValid,hp,hr,complementRule_true h]
    obtain ⟨t,ht⟩ := first_complete hl (formula_sat htrial) htrial
    simp [ruleImpCheck,ht] at hc
  · rfl

abbrev SectorStep := Rule × List Nat

def selectRules (rs : List Rule) (indices : List Nat) : List Rule :=
  indices.filterMap (fun i => rs[i]?)

theorem selectRules_valid {s : List Bool} {p : List Lit} {rs : List Rule}
    (hs : rulesValid rs p s = true) (indices : List Nat) :
    rulesValid (selectRules rs indices) p s = true := by
  obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp hs
  refine Bool.and_eq_true_iff.mpr ⟨hp,List.all_eq_true.mpr ?_⟩
  intro r hm
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hm
  exact List.all_eq_true.mp hr r (List.mem_of_getElem? hi)

def checkFacts (n : Nat) (p : List Lit) : List SectorStep → List Rule → Option (List Rule)
  | [], rs => some rs
  | step::rest, rs =>
    if ruleImpCheck n (selectRules rs step.2) p step.1 then
      checkFacts n p rest (rs ++ [step.1])
    else none

theorem checkFacts_sound {n : Nat} {p : List Lit} {steps : List SectorStep}
    {rs result : List Rule} {s : List Bool} (hl : s.length = n)
    (hs : rulesValid rs p s = true) (hc : checkFacts n p steps rs = some result) :
    rulesValid result p s = true := by
  induction steps generalizing rs with
  | nil => simp [checkFacts] at hc; subst result; exact hs
  | cons step rest ih =>
    simp only [checkFacts] at hc
    split at hc
    · rename_i h
      have hvalid := ruleImpCheck_sound hl (selectRules_valid hs step.2) h
      obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp hs
      apply ih _ hc
      simp [rulesValid,hp,hr,hvalid]
    · contradiction

def sectorFlat (n : Nat) (vs : List (List Nat)) (ids : List (List Nat))
    (nums marks : List Nat) (factIds factCounts premises : List (List Nat))
    (finalRules : List Nat) (i : Nat) (v : Bool) : Bool :=
  let base := boardRules vs (ids.zip nums)
  let p := parseMarks marks
  match checkFacts n p ((factIds.zip factCounts).zip premises) base with
  | none => false
  | some rs => checkLocal n (selectRules rs finalRules) p i v

theorem sectorFlat_sound {n : Nat} {vs ids : List (List Nat)} {nums marks : List Nat}
    {factIds factCounts premises : List (List Nat)} {finalRules : List Nat}
    {s : List Bool} {i : Nat} {v : Bool} (hl : s.length = n)
    (hs : rulesValid (boardRules vs (ids.zip nums)) (parseMarks marks) s = true)
    (hc : sectorFlat n vs ids nums marks factIds factCounts premises finalRules i v = true) :
    value s i = v := by
  simp only [sectorFlat] at hc
  split at hc
  · contradiction
  · rename_i result he
    exact checkLocal_sound hl (selectRules_valid (checkFacts_sound hl hs he) finalRules) hc

def pairParityCheck (vs chosen : List (List Nat)) (p : List Lit)
    (pair : List Nat) (v : Bool) : Bool :=
  let remaining := toggleMany pair (parityBoundary chosen [])
  chosen.all vs.contains &&
    remaining.all (fun j => p.contains (j,false) || p.contains (j,true)) &&
    parity (lookup p) remaining == v

theorem pairParityCheck_sound {vs chosen : List (List Nat)} {p : List Lit} {s : List Bool}
    {pair : List Nat} {v : Bool}
    (hv : ∀ ids ∈ vs, ruleValid s (ids,[0,2]) = true)
    (hp : agrees s p) (hc : pairParityCheck vs chosen p pair v = true) :
    parity (value s) pair = v := by
  unfold pairParityCheck at hc
  obtain ⟨ha,hvalue⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hchosen,hknown⟩ := Bool.and_eq_true_iff.mp ha
  have hpar : parity (value s) (parityBoundary chosen []) = false :=
    parityBoundary_even _ _ [] (fun ids hm => vertex_parity (by
      apply hv ids
      simpa using List.all_eq_true.mp hchosen ids hm))
  have hcov : ∀ j ∈ toggleMany pair (parityBoundary chosen []), ∃ b, (j,b) ∈ p := by
    intro j hj
    have hh := List.all_eq_true.mp hknown j hj
    simp at hh
    rcases hh with hh | hh
    · exact ⟨false,hh⟩
    · exact ⟨true,hh⟩
  have hagree := parity_agrees hp _ hcov
  rw [parity_toggleMany (value s) pair (parityBoundary chosen []),hpar] at hagree
  exact (by simpa using hagree.symm.trans (beq_iff_eq.mp hvalue))

def parityRule (pair : List Nat) (v : Bool) : Rule :=
  (pair,(List.range (pair.length+1)).filter (fun k => (k%2 == 1) == v))

theorem parityRule_valid {s : List Bool} {pair : List Nat} {v : Bool}
    (h : parity (value s) pair = v) : ruleValid s (parityRule pair v) = true := by
  rw [parity_number] at h
  have hle := number_le_length s pair
  simp [ruleValid,parityRule,h]
  omega

abbrev ColorRelation := (List Nat × Bool) × List (List Nat)

def colorRules (relations : List ColorRelation) : List Rule :=
  relations.map (fun rel => parityRule rel.1.1 rel.1.2)

def colorCountFlat (n : Nat) (vs : List (List Nat)) (ids : List (List Nat))
    (nums marks : List Nat) (pairs : List (List Nat)) (bits : List Bool)
    (cuts : List (List (List Nat))) (clue : Nat) (i : Nat) (v : Bool) : Bool :=
  let p := parseMarks marks
  let rs := boardRules vs (ids.zip nums)
  let relations := (pairs.zip bits).zip cuts
  relations.all (fun r => pairParityCheck vs r.2 p r.1.1 r.1.2) &&
    checkLocal n (colorRules relations ++ selectRules rs [clue]) p i v

theorem colorCountFlat_sound {n : Nat} {vs ids pairs : List (List Nat)}
    {nums marks : List Nat} {bits : List Bool} {cuts : List (List (List Nat))}
    {clue i : Nat} {v : Bool} {s : List Bool} (hl : s.length = n)
    (hs : rulesValid (boardRules vs (ids.zip nums)) (parseMarks marks) s = true)
    (hc : colorCountFlat n vs ids nums marks pairs bits cuts clue i v = true) :
    value s i = v := by
  unfold colorCountFlat at hc
  obtain ⟨hrels,hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp hs
  have hv : ∀ es ∈ vs, ruleValid s (es,[0,2]) = true := by
    intro es he
    apply List.all_eq_true.mp hr
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨es,he,rfl⟩))
  apply checkLocal_sound hl _ hcheck
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hp,List.all_eq_true.mpr ?_⟩
  intro r hm
  rcases List.mem_append.mp hm with hm | hm
  · unfold colorRules at hm
    obtain ⟨rel,hrel,rfl⟩ := List.mem_map.mp hm
    exact parityRule_valid (pairParityCheck_sound hv (List.all_eq_true.mp hp) (List.all_eq_true.mp hrels rel hrel))
  · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (selectRules_valid hs [clue])).2 r hm

/-- The outside and inside are represented by false and true. An edge is
selected exactly when it separates cells of different colors. The same
operation reconstructs either adjacent color from the other and the edge. -/
def colorXor (a b : Bool) : Bool := Bool.xor a b

theorem color_from_edge_left (a b e : Bool) (h : e = colorXor a b) :
    a = colorXor e b := by
  cases a <;> cases b <;> cases e <;> simp_all [colorXor]

theorem color_from_edge_right (a b e : Bool) (h : e = colorXor a b) :
    b = colorXor e a := by
  cases a <;> cases b <;> cases e <;> simp_all [colorXor]

theorem color_to_edge (a b e : Bool) (h : e = colorXor a b) :
    e = colorXor a b := h

#print axioms color_from_edge_left
#print axioms color_from_edge_right
#print axioms color_to_edge
end Slitherlink.Verified
