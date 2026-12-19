import Direct300.Schedule

namespace Direct300.S2760

def slice : Slice := ⟨9997808131, 10001261407, 32122766997, 32134412007, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215830 := by decide +kernel

def plan : Schedule 9997808131 10001261407 32122766997 32134412007 :=
  .leaf slice bounds.1

end Direct300.S2760
