import Direct300.Schedule

namespace Direct300.S5450

def slice : Slice := ⟨19131937831, 19135288183, 63446698597, 63458342545, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209397 := by decide +kernel

def plan : Schedule 19131937831 19135288183 63446698597 63458342545 :=
  .leaf slice bounds.1

end Direct300.S5450
