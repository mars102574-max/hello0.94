import Direct300.Schedule

namespace Direct300.S9247

def slice : Slice := ⟨31695880663, 31699155316, 107658774491, 107670418438, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204666 := by decide +kernel

def plan : Schedule 31695880663 31699155316 107658774491 107670418438 :=
  .leaf slice bounds.1

end Direct300.S9247
