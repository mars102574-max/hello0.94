import Direct300.Schedule

namespace Direct300.S1176

def slice : Slice := ⟨4435456385, 4439043344, 13677306781, 13688938748, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 224185 := by decide +kernel

def plan : Schedule 4435456385 4439043344 13677306781 13688938748 :=
  .leaf slice bounds.1

end Direct300.S1176
