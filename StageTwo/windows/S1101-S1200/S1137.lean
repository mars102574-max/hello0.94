import Direct300.Schedule

namespace Direct300.S1137

def slice : Slice := ⟨4295452580, 4299045193, 13223659964, 13235291935, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224539 := by decide +kernel

def plan : Schedule 4295452580 4299045193 13223659964 13235291935 :=
  .leaf slice bounds.1

end Direct300.S1137
