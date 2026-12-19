import Direct300.Schedule

namespace Direct300.S5344

def slice : Slice := ⟨18776647044, 18780000275, 62212439959, 62224083910, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209577 := by decide +kernel

def plan : Schedule 18776647044 18780000275 62212439959 62224083910 :=
  .leaf slice bounds.1

end Direct300.S5344
