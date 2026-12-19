import Direct300.Schedule

namespace Direct300.S8125

def slice : Slice := ⟨28011732626, 28015025490, 94594263257, 94605907205, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205804 := by decide +kernel

def plan : Schedule 28011732626 28015025490 94594263257 94605907205 :=
  .leaf slice bounds.1

end Direct300.S8125
