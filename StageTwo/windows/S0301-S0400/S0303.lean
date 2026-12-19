import Direct300.Schedule

namespace Direct300.S0303

def slice : Slice := ⟨1222764302, 1226602491, 3519795932, 3531456200, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 239887 := by decide +kernel

def plan : Schedule 1222764302 1226602491 3519795932 3531456200 :=
  .leaf slice bounds.1

end Direct300.S0303
