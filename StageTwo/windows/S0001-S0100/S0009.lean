import Direct300.Schedule

namespace Direct300.S0009

def slice : Slice := ⟨40904637, 45466747, 95627163, 107057643, 11430480⟩

theorem bounds : slice.Valid ∧ slice.pages = 285132 := by decide +kernel

def plan : Schedule 40904637 45466747 95627163 107057643 :=
  .leaf slice bounds.1

end Direct300.S0009
