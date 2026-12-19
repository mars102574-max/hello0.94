import Direct300.Schedule

namespace Direct300.S1923

def slice : Slice := ⟨7085077830, 7088588147, 22375894108, 22387539114, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 219395 := by decide +kernel

def plan : Schedule 7085077830 7088588147 22375894108 22387539114 :=
  .leaf slice bounds.1

end Direct300.S1923
