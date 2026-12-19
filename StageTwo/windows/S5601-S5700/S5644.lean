import Direct300.Schedule

namespace Direct300.S5644

def slice : Slice := ⟨19781409573, 19784754812, 65705624779, 65717268730, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209078 := by decide +kernel

def plan : Schedule 19781409573 19784754812 65705624779 65717268730 :=
  .leaf slice bounds.1

end Direct300.S5644
