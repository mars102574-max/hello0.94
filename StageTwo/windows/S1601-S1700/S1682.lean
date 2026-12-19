import Direct300.Schedule

namespace Direct300.S1682

def slice : Slice := ⟨6236539818, 6240071745, 19569446835, 19581091843, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220746 := by decide +kernel

def plan : Schedule 6236539818 6240071745 19569446835 19581091843 :=
  .leaf slice bounds.1

end Direct300.S1682
