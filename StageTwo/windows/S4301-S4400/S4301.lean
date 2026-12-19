import Direct300.Schedule

namespace Direct300.S4301

def slice : Slice := ⟨15263085715, 15266471397, 50067726526, 50079371537, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211606 := by decide +kernel

def plan : Schedule 15263085715 15266471397 50067726526 50079371537 :=
  .leaf slice bounds.1

end Direct300.S4301
