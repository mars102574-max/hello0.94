import Direct300.Schedule

namespace Direct300.S7911

def slice : Slice := ⟨27306655026, 27309951672, 92102458085, 92114102031, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206041 := by decide +kernel

def plan : Schedule 27306655026 27309951672 92102458085 92114102031 :=
  .leaf slice bounds.1

end Direct300.S7911
