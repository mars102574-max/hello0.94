import Direct300.Schedule

namespace Direct300.S7956

def slice : Slice := ⟨27454986405, 27458282247, 92626435807, 92638079756, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205991 := by decide +kernel

def plan : Schedule 27454986405 27458282247 92626435807 92638079756 :=
  .leaf slice bounds.1

end Direct300.S7956
