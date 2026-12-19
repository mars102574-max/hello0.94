import Direct300.Schedule

namespace Direct300.S0204

def slice : Slice := ⟨839207004, 843122244, 2365429571, 2377089837, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 244703 := by decide +kernel

def plan : Schedule 839207004 843122244 2365429571 2377089837 :=
  .leaf slice bounds.1

end Direct300.S0204
