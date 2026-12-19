import Direct300.Schedule

namespace Direct300.S2398

def slice : Slice := ⟨8743834914, 8747310167, 27907273586, 27918918594, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217204 := by decide +kernel

def plan : Schedule 8743834914 8747310167 27907273586 27918918594 :=
  .leaf slice bounds.1

end Direct300.S2398
