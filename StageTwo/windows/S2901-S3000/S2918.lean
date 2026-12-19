import Direct300.Schedule

namespace Direct300.S2918

def slice : Slice := ⟨10542741601, 10546186250, 33962678487, 33974323497, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215291 := by decide +kernel

def plan : Schedule 10542741601 10546186250 33962678487 33974323497 :=
  .leaf slice bounds.1

end Direct300.S2918
