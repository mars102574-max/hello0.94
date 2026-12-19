import Direct300.Schedule

namespace Direct300.S2080

def slice : Slice := ⟨7635205112, 7638702884, 24204160586, 24215805596, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218611 := by decide +kernel

def plan : Schedule 7635205112 7638702884 24204160586 24215805596 :=
  .leaf slice bounds.1

end Direct300.S2080
