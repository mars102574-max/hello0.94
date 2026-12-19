import Direct300.Schedule

namespace Direct300.S7858

def slice : Slice := ⟨27131907032, 27135204632, 91485328765, 91496972712, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206100 := by decide +kernel

def plan : Schedule 27131907032 27135204632 91485328765 91496972712 :=
  .leaf slice bounds.1

end Direct300.S7858
