import Direct300.Schedule

namespace Direct300.S1585

def slice : Slice := ⟨5893474097, 5897015695, 18439880917, 18451525930, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 221350 := by decide +kernel

def plan : Schedule 5893474097 5897015695 18439880917 18451525930 :=
  .leaf slice bounds.1

end Direct300.S1585
