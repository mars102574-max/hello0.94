import Direct300.Schedule

namespace Direct300.S5848

def slice : Slice := ⟨20463309563, 20466649626, 68080990458, 68092634407, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208754 := by decide +kernel

def plan : Schedule 20463309563 20466649626 68080990458 68092634407 :=
  .leaf slice bounds.1

end Direct300.S5848
