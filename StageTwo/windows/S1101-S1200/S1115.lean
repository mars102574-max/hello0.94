import Direct300.Schedule

namespace Direct300.S1115

def slice : Slice := ⟨4216377483, 4219973378, 12967756632, 12979388602, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224744 := by decide +kernel

def plan : Schedule 4216377483 4219973378 12967756632 12979388602 :=
  .leaf slice bounds.1

end Direct300.S1115
