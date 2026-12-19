import Direct300.Schedule

namespace Direct300.S4623

def slice : Slice := ⟨16351448775, 16354823393, 53817152439, 53828796385, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210914 := by decide +kernel

def plan : Schedule 16351448775 16354823393 53817152439 53828796385 :=
  .leaf slice bounds.1

end Direct300.S4623
