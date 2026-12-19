import Direct300.Schedule

namespace Direct300.S8504

def slice : Slice := ⟨29258500797, 29261787220, 99007320080, 99018964028, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205402 := by decide +kernel

def plan : Schedule 29258500797 29261787220 99007320080 99018964028 :=
  .leaf slice bounds.1

end Direct300.S8504
