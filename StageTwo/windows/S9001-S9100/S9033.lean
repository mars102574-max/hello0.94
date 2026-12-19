import Direct300.Schedule

namespace Direct300.S9033

def slice : Slice := ⟨30994753470, 30998031406, 105166969315, 105178613267, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204871 := by decide +kernel

def plan : Schedule 30994753470 30998031406 105166969315 105178613267 :=
  .leaf slice bounds.1

end Direct300.S9033
