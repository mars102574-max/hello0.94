import Direct300.Schedule

namespace Direct300.S4858

def slice : Slice := ⟨17143616847, 17146984118, 56553480549, 56565124496, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210455 := by decide +kernel

def plan : Schedule 17143616847 17146984118 56553480549 56565124496 :=
  .leaf slice bounds.1

end Direct300.S4858
