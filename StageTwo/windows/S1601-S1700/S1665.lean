import Direct300.Schedule

namespace Direct300.S1665

def slice : Slice := ⟨6176482227, 6180015804, 19371481674, 19383126682, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220849 := by decide +kernel

def plan : Schedule 6176482227 6180015804 19371481674 19383126682 :=
  .leaf slice bounds.1

end Direct300.S1665
