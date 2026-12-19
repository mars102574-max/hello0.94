import Direct300.Schedule

namespace Direct300.S5499

def slice : Slice := ⟨19296073601, 19299422643, 64017252116, 64028896065, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209316 := by decide +kernel

def plan : Schedule 19296073601 19299422643 64017252116 64028896065 :=
  .leaf slice bounds.1

end Direct300.S5499
