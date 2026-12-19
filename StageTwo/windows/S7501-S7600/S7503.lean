import Direct300.Schedule

namespace Direct300.S7503

def slice : Slice := ⟨25960098298, 25963402474, 87351726724, 87363370676, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206511 := by decide +kernel

def plan : Schedule 25960098298 25963402474 87351726724 87363370676 :=
  .leaf slice bounds.1

end Direct300.S7503
