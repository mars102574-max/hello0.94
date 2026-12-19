import Direct300.Schedule

namespace Direct300.S0266

def slice : Slice := ⟨1080286807, 1084150025, 3088366079, 3100026346, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 241452 := by decide +kernel

def plan : Schedule 1080286807 1084150025 3088366079 3100026346 :=
  .leaf slice bounds.1

end Direct300.S0266
