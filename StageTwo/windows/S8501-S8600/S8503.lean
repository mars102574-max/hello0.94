import Direct300.Schedule

namespace Direct300.S8503

def slice : Slice := ⟨29255214357, 29258500797, 98995676131, 99007320080, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205403 := by decide +kernel

def plan : Schedule 29255214357 29258500797 98995676131 99007320080 :=
  .leaf slice bounds.1

end Direct300.S8503
