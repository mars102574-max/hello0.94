import Direct300.Schedule

namespace Direct300.S0401

def slice : Slice := ⟨1596214590, 1600000000, 4662502027, 4674162293, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 236589 := by decide +kernel

def plan : Schedule 1596214590 1600000000 4662502027 4674162293 :=
  .leaf slice bounds.1

end Direct300.S0401
