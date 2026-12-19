import Direct300.Schedule

namespace Direct300.S0935

def slice : Slice := ⟨3566501204, 3570126945, 10874002102, 10885634071, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226609 := by decide +kernel

def plan : Schedule 3566501204 3570126945 10874002102 10885634071 :=
  .leaf slice bounds.1

end Direct300.S0935
