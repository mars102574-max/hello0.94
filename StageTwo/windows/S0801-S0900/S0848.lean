import Direct300.Schedule

namespace Direct300.S0848

def slice : Slice := ⟨3250337000, 3253979506, 9862020745, 9873652715, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227657 := by decide +kernel

def plan : Schedule 3250337000 3253979506 9862020745 9873652715 :=
  .leaf slice bounds.1

end Direct300.S0848
