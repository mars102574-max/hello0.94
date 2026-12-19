import Direct300.Schedule

namespace Direct300.S0510

def slice : Slice := ⟨2005353690, 2009085959, 5930415014, 5942046982, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 233267 := by decide +kernel

def plan : Schedule 2005353690 2009085959 5930415014 5942046982 :=
  .leaf slice bounds.1

end Direct300.S0510
