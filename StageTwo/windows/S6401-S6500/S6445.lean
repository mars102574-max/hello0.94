import Direct300.Schedule

namespace Direct300.S6445

def slice : Slice := ⟨22453054932, 22456380907, 75032428252, 75044072204, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207874 := by decide +kernel

def plan : Schedule 22453054932 22456380907 75032428252 75044072204 :=
  .leaf slice bounds.1

end Direct300.S6445
