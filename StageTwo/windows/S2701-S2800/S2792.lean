import Direct300.Schedule

namespace Direct300.S2792

def slice : Slice := ⟨10108285147, 10111736633, 32495407298, 32507052308, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215718 := by decide +kernel

def plan : Schedule 10108285147 10111736633 32495407298 32507052308 :=
  .leaf slice bounds.1

end Direct300.S2792
