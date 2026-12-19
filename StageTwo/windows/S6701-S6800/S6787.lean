import Direct300.Schedule

namespace Direct300.S6787

def slice : Slice := ⟨23589256607, 23592575135, 79014658951, 79026302902, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207408 := by decide +kernel

def plan : Schedule 23589256607 23592575135 79014658951 79026302902 :=
  .leaf slice bounds.1

end Direct300.S6787
