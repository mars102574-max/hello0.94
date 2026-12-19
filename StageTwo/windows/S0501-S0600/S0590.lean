import Direct300.Schedule

namespace Direct300.S0590

def slice : Slice := ⟨2302874243, 2306580354, 6860972584, 6872604552, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 231632 := by decide +kernel

def plan : Schedule 2302874243 2306580354 6860972584 6872604552 :=
  .leaf slice bounds.1

end Direct300.S0590
