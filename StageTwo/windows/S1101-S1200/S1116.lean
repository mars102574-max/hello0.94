import Direct300.Schedule

namespace Direct300.S1116

def slice : Slice := ⟨4219973378, 4223569123, 12979388602, 12991020573, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224735 := by decide +kernel

def plan : Schedule 4219973378 4223569123 12979388602 12991020573 :=
  .leaf slice bounds.1

end Direct300.S1116
