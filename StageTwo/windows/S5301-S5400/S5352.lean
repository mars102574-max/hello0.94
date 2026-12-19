import Direct300.Schedule

namespace Direct300.S5352

def slice : Slice := ⟨18803472120, 18806825131, 62305591554, 62317235502, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209564 := by decide +kernel

def plan : Schedule 18803472120 18806825131 62305591554 62317235502 :=
  .leaf slice bounds.1

end Direct300.S5352
