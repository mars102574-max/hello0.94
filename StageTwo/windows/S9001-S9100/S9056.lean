import Direct300.Schedule

namespace Direct300.S9056

def slice : Slice := ⟨31070142059, 31073419638, 105434780151, 105446424101, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204849 := by decide +kernel

def plan : Schedule 31070142059 31073419638 105434780151 105446424101 :=
  .leaf slice bounds.1

end Direct300.S9056
