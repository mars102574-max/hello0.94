import Direct300.Schedule

namespace Direct300.S6351

def slice : Slice := ⟨22140312805, 22143640901, 73937897011, 73949540959, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208006 := by decide +kernel

def plan : Schedule 22140312805 22143640901 73937897011 73949540959 :=
  .leaf slice bounds.1

end Direct300.S6351
