import Direct300.Schedule

namespace Direct300.S0304

def slice : Slice := ⟨1226602491, 1230440050, 3531456200, 3543116464, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 239848 := by decide +kernel

def plan : Schedule 1226602491 1230440050 3531456200 3543116464 :=
  .leaf slice bounds.1

end Direct300.S0304
