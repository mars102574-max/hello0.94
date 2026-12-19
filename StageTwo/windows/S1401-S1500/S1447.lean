import Direct300.Schedule

namespace Direct300.S1447

def slice : Slice := ⟨5403713050, 5407269578, 16832869619, 16844514629, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222283 := by decide +kernel

def plan : Schedule 5403713050 5407269578 16832869619 16844514629 :=
  .leaf slice bounds.1

end Direct300.S1447
