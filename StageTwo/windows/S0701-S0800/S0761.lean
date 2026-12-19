import Direct300.Schedule

namespace Direct300.S0761

def slice : Slice := ⟨2932629711, 2936290975, 8850039386, 8861671358, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 228829 := by decide +kernel

def plan : Schedule 2932629711 2936290975 8850039386 8861671358 :=
  .leaf slice bounds.1

end Direct300.S0761
