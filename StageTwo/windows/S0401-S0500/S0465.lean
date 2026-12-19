import Direct300.Schedule

namespace Direct300.S0465

def slice : Slice := ⟨1837022242, 1840771280, 5406976381, 5418608351, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 234315 := by decide +kernel

def plan : Schedule 1837022242 1840771280 5406976381 5418608351 :=
  .leaf slice bounds.1

end Direct300.S0465
