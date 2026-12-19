import Direct300.Schedule

namespace Direct300.S0461

def slice : Slice := ⟨1822022156, 1825772770, 5360448502, 5372080473, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 234414 := by decide +kernel

def plan : Schedule 1822022156 1825772770 5360448502 5372080473 :=
  .leaf slice bounds.1

end Direct300.S0461
