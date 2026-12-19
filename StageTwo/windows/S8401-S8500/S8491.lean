import Direct300.Schedule

namespace Direct300.S8491

def slice : Slice := ⟨29215775784, 29219062423, 98855948739, 98867592689, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205415 := by decide +kernel

def plan : Schedule 29215775784 29219062423 98855948739 98867592689 :=
  .leaf slice bounds.1

end Direct300.S8491
