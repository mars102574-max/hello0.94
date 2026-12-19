import Direct300.Schedule

namespace Direct300.S0466

def slice : Slice := ⟨1840771280, 1844519926, 5418608351, 5430240321, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 234291 := by decide +kernel

def plan : Schedule 1840771280 1844519926 5418608351 5430240321 :=
  .leaf slice bounds.1

end Direct300.S0466
