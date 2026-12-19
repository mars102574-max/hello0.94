import Direct300.Schedule

namespace Direct300.S8623

def slice : Slice := ⟨29649469343, 29652753808, 100392950061, 100404594011, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205280 := by decide +kernel

def plan : Schedule 29649469343 29652753808 100392950061 100404594011 :=
  .leaf slice bounds.1

end Direct300.S8623
