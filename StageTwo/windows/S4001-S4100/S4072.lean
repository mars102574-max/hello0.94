import Direct300.Schedule

namespace Direct300.S4072

def slice : Slice := ⟨14486831344, 14490225222, 47401019369, 47412664378, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212118 := by decide +kernel

def plan : Schedule 14486831344 14490225222 47401019369 47412664378 :=
  .leaf slice bounds.1

end Direct300.S4072
