import Direct300.Schedule

namespace Direct300.S7204

def slice : Slice := ⟨24971285544, 24974595525, 83870185852, 83881829804, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206874 := by decide +kernel

def plan : Schedule 24971285544 24974595525 83870185852 83881829804 :=
  .leaf slice bounds.1

end Direct300.S7204
