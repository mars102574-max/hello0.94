import Direct300.Schedule

namespace Direct300.S7879

def slice : Slice := ⟨27201152852, 27204450074, 91729851702, 91741495652, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206077 := by decide +kernel

def plan : Schedule 27201152852 27204450074 91729851702 91741495652 :=
  .leaf slice bounds.1

end Direct300.S7879
