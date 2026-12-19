import Direct300.Schedule

namespace Direct300.S5151

def slice : Slice := ⟨18128952907, 18132311541, 59965157724, 59976801674, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209915 := by decide +kernel

def plan : Schedule 18128952907 18132311541 59965157724 59976801674 :=
  .leaf slice bounds.1

end Direct300.S5151
