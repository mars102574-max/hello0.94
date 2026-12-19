import Direct300.Schedule

namespace Direct300.S0509

def slice : Slice := ⟨2001621066, 2005353690, 5918783045, 5930415014, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233289 := by decide +kernel

def plan : Schedule 2001621066 2005353690 5918783045 5930415014 :=
  .leaf slice bounds.1

end Direct300.S0509
