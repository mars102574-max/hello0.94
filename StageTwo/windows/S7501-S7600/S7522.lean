import Direct300.Schedule

namespace Direct300.S7522

def slice : Slice := ⟨26022874384, 26026178198, 87572961766, 87584605712, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206489 := by decide +kernel

def plan : Schedule 26022874384 26026178198 87572961766 87584605712 :=
  .leaf slice bounds.1

end Direct300.S7522
