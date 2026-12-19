import Direct300.Schedule

namespace Direct300.S8285

def slice : Slice := ⟨28538370866, 28541660973, 96457295159, 96468939111, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205632 := by decide +kernel

def plan : Schedule 28538370866 28541660973 96457295159 96468939111 :=
  .leaf slice bounds.1

end Direct300.S8285
