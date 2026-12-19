import Direct300.Schedule

namespace Direct300.S4418

def slice : Slice := ⟨15658962480, 15662343847, 51430142809, 51441786756, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211336 := by decide +kernel

def plan : Schedule 15658962480 15662343847 51430142809 51441786756 :=
  .leaf slice bounds.1

end Direct300.S4418
