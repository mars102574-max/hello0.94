import Direct300.Schedule

namespace Direct300.S6016

def slice : Slice := ⟨21024094634, 21027430580, 70037173959, 70048817909, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208497 := by decide +kernel

def plan : Schedule 21024094634 21027430580 70037173959 70048817909 :=
  .leaf slice bounds.1

end Direct300.S6016
