import Direct300.Schedule

namespace Direct300.S1554

def slice : Slice := ⟨5783633128, 5787177953, 18078885626, 18090530638, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221552 := by decide +kernel

def plan : Schedule 5783633128 5787177953 18078885626 18090530638 :=
  .leaf slice bounds.1

end Direct300.S1554
