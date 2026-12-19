import Direct300.Schedule

namespace Direct300.S6067

def slice : Slice := ⟨21194197208, 21197531928, 70631015380, 70642659327, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208420 := by decide +kernel

def plan : Schedule 21194197208 21197531928 70631015380 70642659327 :=
  .leaf slice bounds.1

end Direct300.S6067
