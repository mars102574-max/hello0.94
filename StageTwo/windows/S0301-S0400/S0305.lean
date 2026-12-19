import Direct300.Schedule

namespace Direct300.S0305

def slice : Slice := ⟨1230440050, 1234276983, 3543116464, 3554776732, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 239809 := by decide +kernel

def plan : Schedule 1230440050 1234276983 3543116464 3554776732 :=
  .leaf slice bounds.1

end Direct300.S0305
