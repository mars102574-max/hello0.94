import Direct300.Schedule

namespace Direct300.S6650

def slice : Slice := ⟨23134416676, 23137738136, 77419437884, 77431081831, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207592 := by decide +kernel

def plan : Schedule 23134416676 23137738136 77419437884 77431081831 :=
  .leaf slice bounds.1

end Direct300.S6650
