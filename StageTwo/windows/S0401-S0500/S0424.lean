import Direct300.Schedule

namespace Direct300.S0424

def slice : Slice := ⟨1682962587, 1686728527, 4930065626, 4941697597, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 235372 := by decide +kernel

def plan : Schedule 1682962587 1686728527 4930065626 4941697597 :=
  .leaf slice bounds.1

end Direct300.S0424
