import Direct300.Schedule

namespace Direct300.S4230

def slice : Slice := ⟨15022612964, 15026001135, 49240930857, 49252575866, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211761 := by decide +kernel

def plan : Schedule 15022612964 15026001135 49240930857 49252575866 :=
  .leaf slice bounds.1

end Direct300.S4230
