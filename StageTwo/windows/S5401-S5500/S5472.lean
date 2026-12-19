import Direct300.Schedule

namespace Direct300.S5472

def slice : Slice := ⟨19205639384, 19208989147, 63702865481, 63714509432, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209361 := by decide +kernel

def plan : Schedule 19205639384 19208989147 63702865481 63714509432 :=
  .leaf slice bounds.1

end Direct300.S5472
