import Direct300.Schedule

namespace Direct300.S7733

def slice : Slice := ⟨26719563891, 26722863770, 90029835088, 90041479040, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206243 := by decide +kernel

def plan : Schedule 26719563891 26722863770 90029835088 90041479040 :=
  .leaf slice bounds.1

end Direct300.S7733
