import Direct300.Schedule

namespace Direct300.S1773

def slice : Slice := ⟨6557557451, 6561080845, 20629142690, 20640787703, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 220213 := by decide +kernel

def plan : Schedule 6557557451 6561080845 20629142690 20640787703 :=
  .leaf slice bounds.1

end Direct300.S1773
