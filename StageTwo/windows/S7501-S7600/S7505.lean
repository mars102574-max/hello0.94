import Direct300.Schedule

namespace Direct300.S7505

def slice : Slice := ⟨25966706630, 25970010767, 87375014625, 87386658574, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206509 := by decide +kernel

def plan : Schedule 25966706630 25970010767 87375014625 87386658574 :=
  .leaf slice bounds.1

end Direct300.S7505
