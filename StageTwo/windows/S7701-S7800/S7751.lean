import Direct300.Schedule

namespace Direct300.S7751

def slice : Slice := ⟨26778958888, 26782258436, 90239426178, 90251070128, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206222 := by decide +kernel

def plan : Schedule 26778958888 26782258436 90239426178 90251070128 :=
  .leaf slice bounds.1

end Direct300.S7751
