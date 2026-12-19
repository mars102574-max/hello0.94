import Direct300.Schedule

namespace Direct300.S4220

def slice : Slice := ⟨14988729305, 14992117830, 49124480763, 49136125771, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211783 := by decide +kernel

def plan : Schedule 14988729305 14992117830 49124480763 49136125771 :=
  .leaf slice bounds.1

end Direct300.S4220
