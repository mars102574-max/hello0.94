import Direct300.Schedule

namespace Direct300.S5589

def slice : Slice := ⟨19597381473, 19600728141, 65065207564, 65076851511, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209167 := by decide +kernel

def plan : Schedule 19597381473 19600728141 65065207564 65076851511 :=
  .leaf slice bounds.1

end Direct300.S5589
