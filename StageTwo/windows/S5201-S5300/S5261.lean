import Direct300.Schedule

namespace Direct300.S5261

def slice : Slice := ⟨18498232695, 18501588223, 61245992159, 61257636109, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209721 := by decide +kernel

def plan : Schedule 18498232695 18501588223 61245992159 61257636109 :=
  .leaf slice bounds.1

end Direct300.S5261
