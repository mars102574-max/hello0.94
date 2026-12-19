import Direct300.Schedule

namespace Direct300.S1139

def slice : Slice := ⟨4302637657, 4306229975, 13246923902, 13258555874, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224520 := by decide +kernel

def plan : Schedule 4302637657 4306229975 13246923902 13258555874 :=
  .leaf slice bounds.1

end Direct300.S1139
