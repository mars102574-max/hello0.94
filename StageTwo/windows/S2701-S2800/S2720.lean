import Direct300.Schedule

namespace Direct300.S2720

def slice : Slice := ⟨9859630707, 9863086251, 31656966621, 31668611628, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215972 := by decide +kernel

def plan : Schedule 9859630707 9863086251 31656966621 31668611628 :=
  .leaf slice bounds.1

end Direct300.S2720
