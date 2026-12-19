import Direct300.Schedule

namespace Direct300.S1772

def slice : Slice := ⟨6554033967, 6557557451, 20617497682, 20629142690, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220218 := by decide +kernel

def plan : Schedule 6554033967 6557557451 20617497682 20629142690 :=
  .leaf slice bounds.1

end Direct300.S1772
