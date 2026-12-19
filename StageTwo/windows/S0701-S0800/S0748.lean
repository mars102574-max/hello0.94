import Direct300.Schedule

namespace Direct300.S0748

def slice : Slice := ⟨2885012326, 2888676592, 8698823783, 8710455751, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229017 := by decide +kernel

def plan : Schedule 2885012326 2888676592 8698823783 8710455751 :=
  .leaf slice bounds.1

end Direct300.S0748
