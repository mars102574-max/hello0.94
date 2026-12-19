import Direct300.Schedule

namespace Direct300.S4104

def slice : Slice := ⟨14595417198, 14598809901, 47773659669, 47785304679, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212044 := by decide +kernel

def plan : Schedule 14595417198 14598809901 47773659669 47785304679 :=
  .leaf slice bounds.1

end Direct300.S4104
