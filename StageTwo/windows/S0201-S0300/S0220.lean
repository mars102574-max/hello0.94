import Direct300.Schedule

namespace Direct300.S0220

def slice : Slice := ⟨901737113, 905637409, 2551993831, 2563654097, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 243769 := by decide +kernel

def plan : Schedule 901737113 905637409 2551993831 2563654097 :=
  .leaf slice bounds.1

end Direct300.S0220
