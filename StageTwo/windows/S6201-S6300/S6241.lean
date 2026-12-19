import Direct300.Schedule

namespace Direct300.S6241

def slice : Slice := ⟨21774082388, 21777413012, 72657062575, 72668706526, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208164 := by decide +kernel

def plan : Schedule 21774082388 21777413012 72657062575 72668706526 :=
  .leaf slice bounds.1

end Direct300.S6241
