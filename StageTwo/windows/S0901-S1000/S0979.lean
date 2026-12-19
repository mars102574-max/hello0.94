import Direct300.Schedule

namespace Direct300.S0979

def slice : Slice := ⟨3725863794, 3729481694, 11385808763, 11397440734, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226119 := by decide +kernel

def plan : Schedule 3725863794 3729481694 11385808763 11397440734 :=
  .leaf slice bounds.1

end Direct300.S0979
