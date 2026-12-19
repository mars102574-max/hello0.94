import Direct300.Schedule

namespace Direct300.S9234

def slice : Slice := ⟨31653308786, 31656583637, 107507403147, 107519047098, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204679 := by decide +kernel

def plan : Schedule 31653308786 31656583637 107507403147 107519047098 :=
  .leaf slice bounds.1

end Direct300.S9234
