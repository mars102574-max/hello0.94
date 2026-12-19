import Direct300.Schedule

namespace Direct300.S4231

def slice : Slice := ⟨15026001135, 15029389271, 49252575866, 49264220877, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211759 := by decide +kernel

def plan : Schedule 15026001135 15029389271 49252575866 49264220877 :=
  .leaf slice bounds.1

end Direct300.S4231
