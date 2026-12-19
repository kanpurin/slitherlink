import GraphProof

namespace Slitherlink.Verified

-- Canonical local diagrams. Coordinates are relabeled by the browser and
-- every actual occurrence is also checked by localFlat.
def diagonal33 : List Rule := [([0,1,2,3],[3]),([4,5,6,7],[3]),([2,3,4,5],[0,2])]
def diagonal03 : List Rule := [([0,1,2,3],[0]),([4,5,6,7],[3]),([2,3,4,5],[0,2])]
def adjacent33 : List Rule :=
  [([0,1,2,3],[3]),([3,4,5,6],[3]),([0,3,4,7],[0,2]),([1,3,5,8],[0,2])]
def adjacent03 : List Rule := [([0,1,2,3],[0]),([3,4,5,6],[3])]
def diagonal323 : List Rule :=
  [([0,1,2,3],[3]),([4,5,6,7],[2]),([8,9,10,11],[3]),
   ([2,3,4,5],[0,2]),([6,7,8,9],[0,2])]
def corner (n : Nat) : List Rule := [([0,1,2,3],[n]),([0,2],[0,2])]
def corner2 : List Rule :=
  [([0,1,2,3],[2]),([0,2],[0,2]),([0,3,4],[0,2]),([2,1,5],[0,2])]
def entering (n : Nat) : List Rule := [([0,1,2,3],[n]),([0,1,4,5],[0,2])]
def incoming : List Lit := [(4,true),(5,false)]

/-- Each of the two 3s uses exactly one edge at their shared corner. -/
theorem diagonal33_sound {s : List Bool} (h : s.length = 8)
    (hs : rulesValid diagonal33 [] s = true) :
    value s 0 = true ∧ value s 1 = true ∧ value s 6 = true ∧ value s 7 = true :=
  ⟨checkLocal_sound h hs (by decide),
   checkLocal_sound h hs (by decide),
   checkLocal_sound h hs (by decide),
   checkLocal_sound h hs (by decide)⟩

theorem diagonal03_sound {s : List Bool} (h : s.length = 8)
    (hs : rulesValid diagonal03 [] s = true) :
    value s 4 = true ∧ value s 5 = true :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

/-- The far edge of each adjacent 3 is forced by the two shared vertices.
The shared edge itself additionally requires the global loop condition. -/
theorem adjacent33_sound {s : List Bool} (h : s.length = 9)
    (hs : rulesValid adjacent33 [] s = true) :
    value s 2 = true ∧ value s 6 = true :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

theorem adjacent03_sound {s : List Bool} (h : s.length = 7)
    (hs : rulesValid adjacent03 [] s = true) :
    value s 3 = false ∧ value s 4 = true ∧ value s 5 = true ∧ value s 6 = true :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide),
   checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

set_option maxHeartbeats 1000000 in
theorem diagonal323_sound {s : List Bool} (h : s.length = 12)
    (hs : rulesValid diagonal323 [] s = true) :
    value s 0 = true ∧ value s 1 = true ∧ value s 10 = true ∧ value s 11 = true :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide),
   checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

theorem corner1_sound {s : List Bool} (h : s.length = 4)
    (hs : rulesValid (corner 1) [] s = true) :
    value s 0 = false ∧ value s 2 = false :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

theorem corner3_sound {s : List Bool} (h : s.length = 4)
    (hs : rulesValid (corner 3) [] s = true) :
    value s 0 = true ∧ value s 2 = true :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

theorem corner2_sound {s : List Bool} (h : s.length = 6)
    (hs : rulesValid corner2 [] s = true) :
    value s 4 = true ∧ value s 5 = true :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

theorem entering1_sound {s : List Bool} (h : s.length = 6)
    (hs : rulesValid (entering 1) incoming s = true) :
    value s 2 = false ∧ value s 3 = false :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

theorem entering3_sound {s : List Bool} (h : s.length = 6)
    (hs : rulesValid (entering 3) incoming s = true) :
    value s 2 = true ∧ value s 3 = true :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

theorem entering2_sound {s : List Bool} (h : s.length = 6)
    (b : Bool) (hs : rulesValid (entering 2) ((2,b)::incoming) s = true) :
    value s 3 = !b := by
  cases b
  · exact checkLocal_sound h hs (by decide)
  · exact checkLocal_sound h hs (by decide)

#print axioms diagonal33_sound
#print axioms adjacent33_sound
#print axioms diagonal03_sound
#print axioms adjacent03_sound
#print axioms diagonal323_sound
#print axioms corner1_sound
#print axioms corner2_sound
#print axioms corner3_sound
#print axioms entering1_sound
#print axioms entering2_sound
#print axioms entering3_sound


def diagonal11 : List Rule := [([0,1,2,3],[1]),([4,5,6,7],[1]),([2,3,4,5],[0,2])]
def diagonal13 : List Rule := [([0,1,2,3],[1]),([4,5,6,7],[3]),([2,3,4,5],[0,2])]

theorem diagonal11_sound {s : List Bool} (h : s.length = 8)
    (hs : rulesValid diagonal11 [(2,false),(3,false)] s = true) :
    value s 4 = false ∧ value s 5 = false :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

theorem diagonal13_sound {s : List Bool} (h : s.length = 8)
    (hs : rulesValid diagonal13 [(0,false),(1,false)] s = true) :
    value s 6 = true ∧ value s 7 = true :=
  ⟨checkLocal_sound h hs (by decide), checkLocal_sound h hs (by decide)⟩

#print axioms diagonal11_sound
#print axioms diagonal13_sound
end Slitherlink.Verified
