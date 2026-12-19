import Direct300.Schedule

namespace Direct300.S7548

def slice : Slice := ⟨26108767423, 26112070746, 87875704449, 87887348397, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206458 := by decide +kernel

def plan : Schedule 26108767423 26112070746 87875704449 87887348397 :=
  .leaf slice bounds.1

end Direct300.S7548
