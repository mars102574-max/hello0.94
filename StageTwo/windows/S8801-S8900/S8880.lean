import Direct300.Schedule

namespace Direct300.S8880

def slice : Slice := ⟨30493045241, 30496325575, 103385445057, 103397089007, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205021 := by decide +kernel

def plan : Schedule 30493045241 30496325575 103385445057 103397089007 :=
  .leaf slice bounds.1

end Direct300.S8880
