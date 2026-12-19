import Direct300.Schedule

namespace Direct300.S4012

def slice : Slice := ⟨14283130818, 14286526927, 46702318800, 46713963812, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212257 := by decide +kernel

def plan : Schedule 14283130818 14286526927 46702318800 46713963812 :=
  .leaf slice bounds.1

end Direct300.S4012
