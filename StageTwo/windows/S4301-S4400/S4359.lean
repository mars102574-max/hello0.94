import Direct300.Schedule

namespace Direct300.S4359

def slice : Slice := ⟨15459398088, 15462781769, 50743137074, 50754782084, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211481 := by decide +kernel

def plan : Schedule 15459398088 15462781769 50743137074 50754782084 :=
  .leaf slice bounds.1

end Direct300.S4359
