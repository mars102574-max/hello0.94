import Direct300.Schedule

namespace Direct300.S4857

def slice : Slice := ⟨17140249545, 17143616847, 56541836599, 56553480549, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210457 := by decide +kernel

def plan : Schedule 17140249545 17143616847 56541836599 56553480549 :=
  .leaf slice bounds.1

end Direct300.S4857
