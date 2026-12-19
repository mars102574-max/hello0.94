import Direct300.Schedule

namespace Direct300.S4634

def slice : Slice := ⟨16388567817, 16391942083, 53945235879, 53956879829, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210892 := by decide +kernel

def plan : Schedule 16388567817 16391942083 53945235879 53956879829 :=
  .leaf slice bounds.1

end Direct300.S4634
