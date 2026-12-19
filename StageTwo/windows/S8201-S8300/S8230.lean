import Direct300.Schedule

namespace Direct300.S8230

def slice : Slice := ⟨28357388693, 28360679740, 95816877944, 95828521892, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205691 := by decide +kernel

def plan : Schedule 28357388693 28360679740 95816877944 95828521892 :=
  .leaf slice bounds.1

end Direct300.S8230
