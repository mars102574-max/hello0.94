import Direct300.Schedule

namespace Direct300.S5519

def slice : Slice := ⟨19363049398, 19366397909, 64250131105, 64261775053, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209282 := by decide +kernel

def plan : Schedule 19363049398 19366397909 64250131105 64261775053 :=
  .leaf slice bounds.1

end Direct300.S5519
