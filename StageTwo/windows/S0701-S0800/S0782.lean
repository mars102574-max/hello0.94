import Direct300.Schedule

namespace Direct300.S0782

def slice : Slice := ⟨3009468653, 3013125182, 9094310750, 9105942720, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228534 := by decide +kernel

def plan : Schedule 3009468653 3013125182 9094310750 9105942720 :=
  .leaf slice bounds.1

end Direct300.S0782
