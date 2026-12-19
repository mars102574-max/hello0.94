import Direct300.Schedule

namespace Direct300.S1012

def slice : Slice := ⟨3845163803, 3848776070, 11769663763, 11781295733, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225767 := by decide +kernel

def plan : Schedule 3845163803 3848776070 11769663763 11781295733 :=
  .leaf slice bounds.1

end Direct300.S1012
