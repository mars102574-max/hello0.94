import Direct300.Schedule

namespace Direct300.S4819

def slice : Slice := ⟨17012269440, 17015637904, 56099366521, 56111010471, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210529 := by decide +kernel

def plan : Schedule 17012269440 17015637904 56099366521 56111010471 :=
  .leaf slice bounds.1

end Direct300.S4819
