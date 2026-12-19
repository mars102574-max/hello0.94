import Direct300.Schedule

namespace Direct300.S5973

def slice : Slice := ⟨20880626061, 20883963049, 69536484135, 69548128085, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208562 := by decide +kernel

def plan : Schedule 20880626061 20883963049 69536484135 69548128085 :=
  .leaf slice bounds.1

end Direct300.S5973
