import Direct300.Schedule

namespace Direct300.S1811

def slice : Slice := ⟨6691382806, 6694902775, 21071653051, 21083298059, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219999 := by decide +kernel

def plan : Schedule 6691382806 6694902775 21071653051 21083298059 :=
  .leaf slice bounds.1

end Direct300.S1811
