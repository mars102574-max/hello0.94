import Direct300.Schedule

namespace Direct300.S8642

def slice : Slice := ⟨29711871387, 29715155542, 100614185098, 100625829046, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205260 := by decide +kernel

def plan : Schedule 29711871387 29715155542 100614185098 100625829046 :=
  .leaf slice bounds.1

end Direct300.S8642
