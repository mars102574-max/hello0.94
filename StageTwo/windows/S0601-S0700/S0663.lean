import Direct300.Schedule

namespace Direct300.S0663

def slice : Slice := ⟨2572659618, 2576345043, 7710106365, 7721738335, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230340 := by decide +kernel

def plan : Schedule 2572659618 2576345043 7710106365 7721738335 :=
  .leaf slice bounds.1

end Direct300.S0663
