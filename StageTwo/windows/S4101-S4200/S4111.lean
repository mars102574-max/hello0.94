import Direct300.Schedule

namespace Direct300.S4111

def slice : Slice := ⟨14619165351, 14622557798, 47855174735, 47866819745, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212028 := by decide +kernel

def plan : Schedule 14619165351 14622557798 47855174735 47866819745 :=
  .leaf slice bounds.1

end Direct300.S4111
