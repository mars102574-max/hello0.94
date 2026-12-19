import Direct300.Schedule

namespace Direct300.S1812

def slice : Slice := ⟨6694902775, 6698422656, 21083298059, 21094943068, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219993 := by decide +kernel

def plan : Schedule 6694902775 6698422656 21083298059 21094943068 :=
  .leaf slice bounds.1

end Direct300.S1812
