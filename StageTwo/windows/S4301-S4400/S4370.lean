import Direct300.Schedule

namespace Direct300.S4370

def slice : Slice := ⟨15496616696, 15500000000, 50871232179, 50882877185, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 211457 := by decide +kernel

def plan : Schedule 15496616696 15500000000 50871232179 50882877185 :=
  .leaf slice bounds.1

end Direct300.S4370
