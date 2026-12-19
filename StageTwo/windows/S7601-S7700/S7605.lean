import Direct300.Schedule

namespace Direct300.S7605

def slice : Slice := ⟨26297026821, 26300329073, 88539409565, 88551053513, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206391 := by decide +kernel

def plan : Schedule 26297026821 26300329073 88539409565 88551053513 :=
  .leaf slice bounds.1

end Direct300.S7605
