import Direct300.Schedule

namespace Direct300.S8490

def slice : Slice := ⟨29212489128, 29215775784, 98844304789, 98855948739, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205416 := by decide +kernel

def plan : Schedule 29212489128 29215775784 98844304789 98855948739 :=
  .leaf slice bounds.1

end Direct300.S8490
