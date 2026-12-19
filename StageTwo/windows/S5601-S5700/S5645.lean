import Direct300.Schedule

namespace Direct300.S5645

def slice : Slice := ⟨19784754812, 19788100025, 65717268730, 65728912681, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209076 := by decide +kernel

def plan : Schedule 19784754812 19788100025 65717268730 65728912681 :=
  .leaf slice bounds.1

end Direct300.S5645
