import Direct300.Schedule

namespace Direct300.S0487

def slice : Slice := ⟨1919411994, 1923152622, 5662879712, 5674511680, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 233790 := by decide +kernel

def plan : Schedule 1919411994 1923152622 5662879712 5674511680 :=
  .leaf slice bounds.1

end Direct300.S0487
