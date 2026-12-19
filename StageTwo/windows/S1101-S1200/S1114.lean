import Direct300.Schedule

namespace Direct300.S1114

def slice : Slice := ⟨4212781437, 4216377483, 12956124664, 12967756632, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224753 := by decide +kernel

def plan : Schedule 4212781437 4216377483 12956124664 12967756632 :=
  .leaf slice bounds.1

end Direct300.S1114
