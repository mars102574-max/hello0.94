import Direct300.Schedule

namespace Direct300.S0695

def slice : Slice := ⟨2690463480, 2694140609, 8082329392, 8093961362, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229821 := by decide +kernel

def plan : Schedule 2690463480 2694140609 8082329392 8093961362 :=
  .leaf slice bounds.1

end Direct300.S0695
