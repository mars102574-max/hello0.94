import Direct300.Schedule

namespace Direct300.S5409

def slice : Slice := ⟨18994550191, 18997901649, 62969296670, 62980940619, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209467 := by decide +kernel

def plan : Schedule 18994550191 18997901649 62969296670 62980940619 :=
  .leaf slice bounds.1

end Direct300.S5409
