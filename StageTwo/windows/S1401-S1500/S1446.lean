import Direct300.Schedule

namespace Direct300.S1446

def slice : Slice := ⟨5400156408, 5403713050, 16821224609, 16832869619, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222291 := by decide +kernel

def plan : Schedule 5400156408 5403713050 16821224609 16832869619 :=
  .leaf slice bounds.1

end Direct300.S1446
