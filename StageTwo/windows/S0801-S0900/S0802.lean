import Direct300.Schedule

namespace Direct300.S0802

def slice : Slice := ⟨3082557403, 3086209550, 9326950141, 9338582110, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228260 := by decide +kernel

def plan : Schedule 3082557403 3086209550 9326950141 9338582110 :=
  .leaf slice bounds.1

end Direct300.S0802
