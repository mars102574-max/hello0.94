import Direct300.Schedule

namespace Direct300.S6681

def slice : Slice := ⟨23237371909, 23240692701, 77780400313, 77792044265, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207550 := by decide +kernel

def plan : Schedule 23237371909 23240692701 77780400313 77792044265 :=
  .leaf slice bounds.1

end Direct300.S6681
