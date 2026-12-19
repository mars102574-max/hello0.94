import Direct300.Schedule

namespace Direct300.S5150

def slice : Slice := ⟨18125594244, 18128952907, 59953513772, 59965157724, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209917 := by decide +kernel

def plan : Schedule 18125594244 18128952907 59953513772 59965157724 :=
  .leaf slice bounds.1

end Direct300.S5150
