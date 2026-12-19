import Direct300.Schedule

namespace Direct300.S0847

def slice : Slice := ⟨3246694290, 3250337000, 9850388775, 9862020745, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227670 := by decide +kernel

def plan : Schedule 3246694290 3250337000 9850388775 9862020745 :=
  .leaf slice bounds.1

end Direct300.S0847
