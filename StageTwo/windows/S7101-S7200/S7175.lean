import Direct300.Schedule

namespace Direct300.S7175

def slice : Slice := ⟨24875287474, 24878598031, 83532511320, 83544155270, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206910 := by decide +kernel

def plan : Schedule 24875287474 24878598031 83532511320 83544155270 :=
  .leaf slice bounds.1

end Direct300.S7175
