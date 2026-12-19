import Direct300.Schedule

namespace Direct300.S7326

def slice : Slice := ⟨25374957503, 25378265084, 85290747680, 85302391631, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206724 := by decide +kernel

def plan : Schedule 25374957503 25378265084 85290747680 85302391631 :=
  .leaf slice bounds.1

end Direct300.S7326
