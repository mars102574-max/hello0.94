import Direct300.Schedule

namespace Direct300.S0010

def slice : Slice := ⟨45466747, 50000000, 107057643, 118488123, 11430480⟩

theorem bounds : slice.Valid ∧ slice.pages = 283329 := by decide +kernel

def plan : Schedule 45466747 50000000 107057643 118488123 :=
  .leaf slice bounds.1

end Direct300.S0010
