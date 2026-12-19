import Direct300.Schedule

namespace Direct300.S7244

def slice : Slice := ⟨25103669298, 25106978487, 84335943830, 84347587780, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206825 := by decide +kernel

def plan : Schedule 25103669298 25106978487 84335943830 84347587780 :=
  .leaf slice bounds.1

end Direct300.S7244
