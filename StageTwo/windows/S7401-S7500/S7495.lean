import Direct300.Schedule

namespace Direct300.S7495

def slice : Slice := ⟨25933664212, 25936968540, 87258575129, 87270219081, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206521 := by decide +kernel

def plan : Schedule 25933664212 25936968540 87258575129 87270219081 :=
  .leaf slice bounds.1

end Direct300.S7495
