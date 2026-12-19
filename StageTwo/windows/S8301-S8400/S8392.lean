import Direct300.Schedule

namespace Direct300.S8392

def slice : Slice := ⟨28890315951, 28893604244, 97703197749, 97714841695, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205519 := by decide +kernel

def plan : Schedule 28890315951 28893604244 97703197749 97714841695 :=
  .leaf slice bounds.1

end Direct300.S8392
