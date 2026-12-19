import Direct300.Schedule

namespace Direct300.S6091

def slice : Slice := ⟨21274223918, 21277558067, 70910470163, 70922114115, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208385 := by decide +kernel

def plan : Schedule 21274223918 21277558067 70910470163 70922114115 :=
  .leaf slice bounds.1

end Direct300.S6091
