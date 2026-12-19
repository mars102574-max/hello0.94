import Direct300.Schedule

namespace Direct300.S1384

def slice : Slice := ⟨5179418740, 5182982609, 16099234025, 16110879033, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222742 := by decide +kernel

def plan : Schedule 5179418740 5182982609 16099234025 16110879033 :=
  .leaf slice bounds.1

end Direct300.S1384
