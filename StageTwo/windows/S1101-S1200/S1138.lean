import Direct300.Schedule

namespace Direct300.S1138

def slice : Slice := ⟨4299045193, 4302637657, 13235291935, 13246923902, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 224529 := by decide +kernel

def plan : Schedule 4299045193 4302637657 13235291935 13246923902 :=
  .leaf slice bounds.1

end Direct300.S1138
