import Direct300.Schedule

namespace Direct300.S2759

def slice : Slice := ⟨9994354799, 9997808131, 32111121987, 32122766997, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215834 := by decide +kernel

def plan : Schedule 9994354799 9997808131 32111121987 32122766997 :=
  .leaf slice bounds.1

end Direct300.S2759
