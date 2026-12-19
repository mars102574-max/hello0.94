import Direct300.Schedule

namespace Direct300.S5207

def slice : Slice := ⟨18316992583, 18320349627, 60617218888, 60628862839, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209816 := by decide +kernel

def plan : Schedule 18316992583 18320349627 60617218888 60628862839 :=
  .leaf slice bounds.1

end Direct300.S5207
