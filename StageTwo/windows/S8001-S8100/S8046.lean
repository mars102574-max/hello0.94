import Direct300.Schedule

namespace Direct300.S8046

def slice : Slice := ⟨27751541103, 27754835351, 93674391252, 93686035202, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205891 := by decide +kernel

def plan : Schedule 27751541103 27754835351 93674391252 93686035202 :=
  .leaf slice bounds.1

end Direct300.S8046
