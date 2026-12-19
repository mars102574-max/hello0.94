import Direct300.Schedule

namespace Direct300.S4787

def slice : Slice := ⟨16904462342, 16907831792, 55726760140, 55738404090, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210591 := by decide +kernel

def plan : Schedule 16904462342 16907831792 55726760140 55738404090 :=
  .leaf slice bounds.1

end Direct300.S4787
