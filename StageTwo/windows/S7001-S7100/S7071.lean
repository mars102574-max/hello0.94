import Direct300.Schedule

namespace Direct300.S7071

def slice : Slice := ⟨24530880122, 24534192769, 82321540581, 82333184531, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207041 := by decide +kernel

def plan : Schedule 24530880122 24534192769 82321540581 82333184531 :=
  .leaf slice bounds.1

end Direct300.S7071
