import Direct300.Schedule

namespace Direct300.S4824

def slice : Slice := ⟨17029111453, 17032479763, 56157586269, 56169230216, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210520 := by decide +kernel

def plan : Schedule 17029111453 17032479763 56157586269 56169230216 :=
  .leaf slice bounds.1

end Direct300.S4824
