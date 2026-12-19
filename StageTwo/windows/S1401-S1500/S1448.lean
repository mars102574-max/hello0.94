import Direct300.Schedule

namespace Direct300.S1448

def slice : Slice := ⟨5407269578, 5410825992, 16844514629, 16856159637, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222276 := by decide +kernel

def plan : Schedule 5407269578 5410825992 16844514629 16856159637 :=
  .leaf slice bounds.1

end Direct300.S1448
