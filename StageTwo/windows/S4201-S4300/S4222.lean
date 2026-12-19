import Direct300.Schedule

namespace Direct300.S4222

def slice : Slice := ⟨14995506320, 14998894775, 49147770779, 49159415791, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211779 := by decide +kernel

def plan : Schedule 14995506320 14998894775 49147770779 49159415791 :=
  .leaf slice bounds.1

end Direct300.S4222
