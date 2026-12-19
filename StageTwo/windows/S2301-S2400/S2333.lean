import Direct300.Schedule

namespace Direct300.S2333

def slice : Slice := ⟨8517801369, 8521280950, 27150347970, 27161992982, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217474 := by decide +kernel

def plan : Schedule 8517801369 8521280950 27150347970 27161992982 :=
  .leaf slice bounds.1

end Direct300.S2333
