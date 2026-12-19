import Direct300.Schedule

namespace Direct300.S7309

def slice : Slice := ⟨25318725649, 25322033561, 85092800542, 85104444490, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206745 := by decide +kernel

def plan : Schedule 25318725649 25322033561 85092800542 85104444490 :=
  .leaf slice bounds.1

end Direct300.S7309
