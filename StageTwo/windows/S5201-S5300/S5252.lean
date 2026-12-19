import Direct300.Schedule

namespace Direct300.S5252

def slice : Slice := ⟨18468031687, 18471387467, 61141196611, 61152840564, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209737 := by decide +kernel

def plan : Schedule 18468031687 18471387467 61141196611 61152840564 :=
  .leaf slice bounds.1

end Direct300.S5252
