import Direct300.Schedule

namespace Direct300.S7580

def slice : Slice := ⟨26214464426, 26217767147, 88248310830, 88259954780, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206421 := by decide +kernel

def plan : Schedule 26214464426 26217767147 88248310830 88259954780 :=
  .leaf slice bounds.1

end Direct300.S7580
