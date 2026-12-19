import Direct300.Schedule

namespace Direct300.S5053

def slice : Slice := ⟨17799667271, 17803028733, 58824050682, 58835694631, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210092 := by decide +kernel

def plan : Schedule 17799667271 17803028733 58824050682 58835694631 :=
  .leaf slice bounds.1

end Direct300.S5053
