import Direct300.Schedule

namespace Direct300.S4221

def slice : Slice := ⟨14992117830, 14995506320, 49136125771, 49147770779, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211781 := by decide +kernel

def plan : Schedule 14992117830 14995506320 49136125771 49147770779 :=
  .leaf slice bounds.1

end Direct300.S4221
