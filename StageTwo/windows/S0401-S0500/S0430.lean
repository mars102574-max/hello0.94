import Direct300.Schedule

namespace Direct300.S0430

def slice : Slice := ⟨1705551748, 1709315105, 4999857444, 5011489413, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 235210 := by decide +kernel

def plan : Schedule 1705551748 1709315105 4999857444 5011489413 :=
  .leaf slice bounds.1

end Direct300.S0430
