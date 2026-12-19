import Direct300.Schedule

namespace Direct300.S0706

def slice : Slice := ⟨2730898075, 2734572448, 8210281060, 8221913030, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229649 := by decide +kernel

def plan : Schedule 2730898075 2734572448 8210281060 8221913030 :=
  .leaf slice bounds.1

end Direct300.S0706
