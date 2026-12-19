import Direct300.Schedule

namespace Direct300.S0423

def slice : Slice := ⟨1679196213, 1682962587, 4918433655, 4930065626, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 235399 := by decide +kernel

def plan : Schedule 1679196213 1682962587 4918433655 4930065626 :=
  .leaf slice bounds.1

end Direct300.S0423
