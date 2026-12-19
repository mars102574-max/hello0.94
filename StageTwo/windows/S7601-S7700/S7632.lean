import Direct300.Schedule

namespace Direct300.S7632

def slice : Slice := ⟨26386181069, 26389482817, 88853796198, 88865440148, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206360 := by decide +kernel

def plan : Schedule 26386181069 26389482817 88853796198 88865440148 :=
  .leaf slice bounds.1

end Direct300.S7632
