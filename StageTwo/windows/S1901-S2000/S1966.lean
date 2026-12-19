import Direct300.Schedule

namespace Direct300.S1966

def slice : Slice := ⟨7235946757, 7239453531, 22876629511, 22888274521, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219174 := by decide +kernel

def plan : Schedule 7235946757 7239453531 22876629511 22888274521 :=
  .leaf slice bounds.1

end Direct300.S1966
