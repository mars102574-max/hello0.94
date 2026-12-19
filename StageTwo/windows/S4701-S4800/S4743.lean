import Direct300.Schedule

namespace Direct300.S4743

def slice : Slice := ⟨16756175817, 16759546634, 55214426368, 55226070314, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210677 := by decide +kernel

def plan : Schedule 16756175817 16759546634 55214426368 55226070314 :=
  .leaf slice bounds.1

end Direct300.S4743
