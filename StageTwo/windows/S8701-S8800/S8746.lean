import Direct300.Schedule

namespace Direct300.S8746

def slice : Slice := ⟨30053336617, 30056619088, 101825155838, 101836799786, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205155 := by decide +kernel

def plan : Schedule 30053336617 30056619088 101825155838 101836799786 :=
  .leaf slice bounds.1

end Direct300.S8746
