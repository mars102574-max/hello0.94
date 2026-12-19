import Direct300.Schedule

namespace Direct300.S4125

def slice : Slice := ⟨14666656295, 14670048232, 48018204870, 48029849877, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211997 := by decide +kernel

def plan : Schedule 14666656295 14670048232 48018204870 48029849877 :=
  .leaf slice bounds.1

end Direct300.S4125
