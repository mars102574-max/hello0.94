import Direct300.Schedule

namespace Direct300.S2045

def slice : Slice := ⟨7512734540, 7516235017, 23796585256, 23808230265, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218780 := by decide +kernel

def plan : Schedule 7512734540 7516235017 23796585256 23808230265 :=
  .leaf slice bounds.1

end Direct300.S2045
