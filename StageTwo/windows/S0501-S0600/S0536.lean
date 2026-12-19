import Direct300.Schedule

namespace Direct300.S0536

def slice : Slice := ⟨2102279563, 2106002866, 6232846223, 6244478192, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232707 := by decide +kernel

def plan : Schedule 2102279563 2106002866 6232846223 6244478192 :=
  .leaf slice bounds.1

end Direct300.S0536
