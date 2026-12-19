import Direct300.Schedule

namespace Direct300.S7988

def slice : Slice := ⟨27560444525, 27563739798, 92999042187, 93010686137, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205955 := by decide +kernel

def plan : Schedule 27560444525 27563739798 92999042187 93010686137 :=
  .leaf slice bounds.1

end Direct300.S7988
