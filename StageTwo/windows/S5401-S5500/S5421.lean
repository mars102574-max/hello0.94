import Direct300.Schedule

namespace Direct300.S5421

def slice : Slice := ⟨19034765904, 19038117038, 63109024062, 63120668011, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209446 := by decide +kernel

def plan : Schedule 19034765904 19038117038 63109024062 63120668011 :=
  .leaf slice bounds.1

end Direct300.S5421
