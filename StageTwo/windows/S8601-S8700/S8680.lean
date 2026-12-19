import Direct300.Schedule

namespace Direct300.S8680

def slice : Slice := ⟨29836657843, 29839941380, 101056655178, 101068299125, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205222 := by decide +kernel

def plan : Schedule 29836657843 29839941380 101056655178 101068299125 :=
  .leaf slice bounds.1

end Direct300.S8680
