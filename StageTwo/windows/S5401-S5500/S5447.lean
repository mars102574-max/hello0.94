import Direct300.Schedule

namespace Direct300.S5447

def slice : Slice := ⟨19121886613, 19125237045, 63411766749, 63423410695, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209402 := by decide +kernel

def plan : Schedule 19121886613 19125237045 63411766749 63423410695 :=
  .leaf slice bounds.1

end Direct300.S5447
