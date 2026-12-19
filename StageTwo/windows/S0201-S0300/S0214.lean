import Direct300.Schedule

namespace Direct300.S0214

def slice : Slice := ⟨878316310, 882222066, 2482032233, 2493692501, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 244110 := by decide +kernel

def plan : Schedule 878316310 882222066 2482032233 2493692501 :=
  .leaf slice bounds.1

end Direct300.S0214
