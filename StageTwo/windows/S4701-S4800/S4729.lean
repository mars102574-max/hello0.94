import Direct300.Schedule

namespace Direct300.S4729

def slice : Slice := ⟨16708981085, 16712352340, 55051411076, 55063055022, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210704 := by decide +kernel

def plan : Schedule 16708981085 16712352340 55051411076 55063055022 :=
  .leaf slice bounds.1

end Direct300.S4729
