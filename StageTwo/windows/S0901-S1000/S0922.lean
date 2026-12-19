import Direct300.Schedule

namespace Direct300.S0922

def slice : Slice := ⟨3519349843, 3522977979, 10722786495, 10734418465, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226759 := by decide +kernel

def plan : Schedule 3519349843 3522977979 10722786495 10734418465 :=
  .leaf slice bounds.1

end Direct300.S0922
