import Direct300.Schedule

namespace Direct300.S7802

def slice : Slice := ⟨26947212500, 26950511116, 90833267599, 90844911548, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206164 := by decide +kernel

def plan : Schedule 26947212500 26950511116 90833267599 90844911548 :=
  .leaf slice bounds.1

end Direct300.S7802
