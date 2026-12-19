import Direct300.Schedule

namespace Direct300.S4110

def slice : Slice := ⟨14615772867, 14619165351, 47843529725, 47855174735, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212031 := by decide +kernel

def plan : Schedule 14615772867 14619165351 47843529725 47855174735 :=
  .leaf slice bounds.1

end Direct300.S4110
