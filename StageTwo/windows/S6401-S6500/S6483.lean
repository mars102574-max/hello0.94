import Direct300.Schedule

namespace Direct300.S6483

def slice : Slice := ⟨22579426249, 22582751375, 75474898331, 75486542281, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207821 := by decide +kernel

def plan : Schedule 22579426249 22582751375 75474898331 75486542281 :=
  .leaf slice bounds.1

end Direct300.S6483
