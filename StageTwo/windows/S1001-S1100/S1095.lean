import Direct300.Schedule

namespace Direct300.S1095

def slice : Slice := ⟨4144427692, 4148026633, 12735117241, 12746749209, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224934 := by decide +kernel

def plan : Schedule 4144427692 4148026633 12735117241 12746749209 :=
  .leaf slice bounds.1

end Direct300.S1095
