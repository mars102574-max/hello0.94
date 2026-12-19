import Direct300.Schedule

namespace Direct300.S7421

def slice : Slice := ⟨25689091038, 25692396780, 86396922873, 86408566823, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206609 := by decide +kernel

def plan : Schedule 25689091038 25692396780 86396922873 86408566823 :=
  .leaf slice bounds.1

end Direct300.S7421
