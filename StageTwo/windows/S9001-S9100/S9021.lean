import Direct300.Schedule

namespace Direct300.S9021

def slice : Slice := ⟨30955417033, 30958695155, 105027241923, 105038885872, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204883 := by decide +kernel

def plan : Schedule 30955417033 30958695155 105027241923 105038885872 :=
  .leaf slice bounds.1

end Direct300.S9021
