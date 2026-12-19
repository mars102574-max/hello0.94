import Direct300.Schedule

namespace Direct300.S6140

def slice : Slice := ⟨21437569259, 21440902245, 71481023687, 71492667635, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208312 := by decide +kernel

def plan : Schedule 21437569259 21440902245 71481023687 71492667635 :=
  .leaf slice bounds.1

end Direct300.S6140
