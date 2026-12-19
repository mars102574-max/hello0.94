import Direct300.Schedule

namespace Direct300.S6446

def slice : Slice := ⟨22456380907, 22459706859, 75044072204, 75055716154, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207872 := by decide +kernel

def plan : Schedule 22456380907 22459706859 75044072204 75055716154 :=
  .leaf slice bounds.1

end Direct300.S6446
