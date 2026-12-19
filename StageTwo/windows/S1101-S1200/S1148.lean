import Direct300.Schedule

namespace Direct300.S1148

def slice : Slice := ⟨4334963223, 4338554220, 13351611629, 13363243600, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224438 := by decide +kernel

def plan : Schedule 4334963223 4338554220 13351611629 13363243600 :=
  .leaf slice bounds.1

end Direct300.S1148
