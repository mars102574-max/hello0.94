import Direct300.Schedule

namespace Direct300.S5562

def slice : Slice := ⟨19507011516, 19510358893, 64750820928, 64762464879, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209212 := by decide +kernel

def plan : Schedule 19507011516 19510358893 64750820928 64762464879 :=
  .leaf slice bounds.1

end Direct300.S5562
