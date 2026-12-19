import Direct300.Schedule

namespace Direct300.S6614

def slice : Slice := ⟨23014829642, 23018151884, 77000255703, 77011899651, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207641 := by decide +kernel

def plan : Schedule 23014829642 23018151884 77000255703 77011899651 :=
  .leaf slice bounds.1

end Direct300.S6614
