import Direct300.Schedule

namespace Direct300.S7294

def slice : Slice := ⟨25269104617, 25272412823, 84918141299, 84929785249, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206763 := by decide +kernel

def plan : Schedule 25269104617 25272412823 84918141299 84929785249 :=
  .leaf slice bounds.1

end Direct300.S7294
