import Direct300.Schedule

namespace Direct300.S7221

def slice : Slice := ⟨25027552509, 25030862152, 84068132992, 84079776941, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206853 := by decide +kernel

def plan : Schedule 25027552509 25030862152 84068132992 84079776941 :=
  .leaf slice bounds.1

end Direct300.S7221
