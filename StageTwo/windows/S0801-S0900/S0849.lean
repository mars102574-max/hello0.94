import Direct300.Schedule

namespace Direct300.S0849

def slice : Slice := ⟨3253979506, 3257621809, 9873652715, 9885284684, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227644 := by decide +kernel

def plan : Schedule 3253979506 3257621809 9873652715 9885284684 :=
  .leaf slice bounds.1

end Direct300.S0849
