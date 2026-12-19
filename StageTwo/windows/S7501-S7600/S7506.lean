import Direct300.Schedule

namespace Direct300.S7506

def slice : Slice := ⟨25970010767, 25973314886, 87386658574, 87398302526, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206508 := by decide +kernel

def plan : Schedule 25970010767 25973314886 87386658574 87398302526 :=
  .leaf slice bounds.1

end Direct300.S7506
