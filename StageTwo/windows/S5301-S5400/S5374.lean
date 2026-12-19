import Direct300.Schedule

namespace Direct300.S5374

def slice : Slice := ⟨18877232045, 18880584455, 62561758441, 62573402391, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209526 := by decide +kernel

def plan : Schedule 18877232045 18880584455 62561758441 62573402391 :=
  .leaf slice bounds.1

end Direct300.S5374
