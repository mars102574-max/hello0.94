import Direct300.Schedule

namespace Direct300.S1413

def slice : Slice := ⟨5282722829, 5286283275, 16436939297, 16448584308, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222528 := by decide +kernel

def plan : Schedule 5282722829 5286283275 16436939297 16448584308 :=
  .leaf slice bounds.1

end Direct300.S1413
