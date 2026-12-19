import Direct300.Schedule

namespace Direct300.S6960

def slice : Slice := ⟨24163049715, 24166364629, 81029062199, 81040706148, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207183 := by decide +kernel

def plan : Schedule 24163049715 24166364629 81029062199 81040706148 :=
  .leaf slice bounds.1

end Direct300.S6960
