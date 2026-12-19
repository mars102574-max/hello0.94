import Direct300.Schedule

namespace Direct300.S2332

def slice : Slice := ⟨8514321721, 8517801369, 27138702961, 27150347970, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217478 := by decide +kernel

def plan : Schedule 8514321721 8517801369 27138702961 27150347970 :=
  .leaf slice bounds.1

end Direct300.S2332
