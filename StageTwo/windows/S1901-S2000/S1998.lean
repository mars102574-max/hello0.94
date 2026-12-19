import Direct300.Schedule

namespace Direct300.S1998

def slice : Slice := ⟨7348123355, 7351627545, 23249269814, 23260914822, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219012 := by decide +kernel

def plan : Schedule 7348123355 7351627545 23249269814 23260914822 :=
  .leaf slice bounds.1

end Direct300.S1998
