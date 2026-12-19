import Direct300.Schedule

namespace Direct300.S4808

def slice : Slice := ⟨16975214308, 16978583110, 55971283076, 55982927026, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210551 := by decide +kernel

def plan : Schedule 16975214308 16978583110 55971283076 55982927026 :=
  .leaf slice bounds.1

end Direct300.S4808
