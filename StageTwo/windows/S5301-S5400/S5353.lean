import Direct300.Schedule

namespace Direct300.S5353

def slice : Slice := ⟨18806825131, 18810178115, 62317235502, 62328879453, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209562 := by decide +kernel

def plan : Schedule 18806825131 18810178115 62317235502 62328879453 :=
  .leaf slice bounds.1

end Direct300.S5353
