import Direct300.Schedule

namespace Direct300.S0267

def slice : Slice := ⟨1084150025, 1088012517, 3100026346, 3111686612, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 241406 := by decide +kernel

def plan : Schedule 1084150025 1088012517 3100026346 3111686612 :=
  .leaf slice bounds.1

end Direct300.S0267
