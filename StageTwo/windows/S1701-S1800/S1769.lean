import Direct300.Schedule

namespace Direct300.S1769

def slice : Slice := ⟨6543462967, 6546986725, 20582562655, 20594207664, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220235 := by decide +kernel

def plan : Schedule 6543462967 6546986725 20582562655 20594207664 :=
  .leaf slice bounds.1

end Direct300.S1769
