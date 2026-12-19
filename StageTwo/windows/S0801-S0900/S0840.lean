import Direct300.Schedule

namespace Direct300.S0840

def slice : Slice := ⟨3221189604, 3224833745, 9768964988, 9780596957, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227759 := by decide +kernel

def plan : Schedule 3221189604 3224833745 9768964988 9780596957 :=
  .leaf slice bounds.1

end Direct300.S0840
