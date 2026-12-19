import Direct300.Schedule

namespace Direct300.S1982

def slice : Slice := ⟨7292045391, 7295550867, 23062949663, 23074594671, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219093 := by decide +kernel

def plan : Schedule 7292045391 7295550867 23062949663 23074594671 :=
  .leaf slice bounds.1

end Direct300.S1982
