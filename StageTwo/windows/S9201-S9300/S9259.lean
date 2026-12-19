import Direct300.Schedule

namespace Direct300.S9259

def slice : Slice := ⟨31735175508, 31738449980, 107798501882, 107810145831, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204655 := by decide +kernel

def plan : Schedule 31735175508 31738449980 107798501882 107810145831 :=
  .leaf slice bounds.1

end Direct300.S9259
