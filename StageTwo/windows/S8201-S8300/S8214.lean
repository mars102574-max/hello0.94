import Direct300.Schedule

namespace Direct300.S8214

def slice : Slice := ⟨28304729591, 28308020914, 95630574755, 95642218704, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205708 := by decide +kernel

def plan : Schedule 28304729591 28308020914 95630574755 95642218704 :=
  .leaf slice bounds.1

end Direct300.S8214
