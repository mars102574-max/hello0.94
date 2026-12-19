import Direct300.Schedule

namespace Direct300.S4360

def slice : Slice := ⟨15462781769, 15466165415, 50754782084, 50766427091, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211478 := by decide +kernel

def plan : Schedule 15462781769 15466165415 50754782084 50766427091 :=
  .leaf slice bounds.1

end Direct300.S4360
