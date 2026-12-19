import Direct300.Schedule

namespace Direct300.S6959

def slice : Slice := ⟨24159734780, 24163049715, 81017418248, 81029062199, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207184 := by decide +kernel

def plan : Schedule 24159734780 24163049715 81017418248 81029062199 :=
  .leaf slice bounds.1

end Direct300.S6959
