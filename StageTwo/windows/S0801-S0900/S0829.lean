import Direct300.Schedule

namespace Direct300.S0829

def slice : Slice := ⟨3181090423, 3184736841, 9641013321, 9652645292, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227902 := by decide +kernel

def plan : Schedule 3181090423 3184736841 9641013321 9652645292 :=
  .leaf slice bounds.1

end Direct300.S0829
