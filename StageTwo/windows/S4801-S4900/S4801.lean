import Direct300.Schedule

namespace Direct300.S4801

def slice : Slice := ⟨16951631831, 16955000849, 55889775431, 55901419382, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210564 := by decide +kernel

def plan : Schedule 16951631831 16955000849 55889775431 55901419382 :=
  .leaf slice bounds.1

end Direct300.S4801
