import Direct300.Schedule

namespace Direct300.S4713

def slice : Slice := ⟨16655036724, 16658408482, 54865107883, 54876751831, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210735 := by decide +kernel

def plan : Schedule 16655036724 16658408482 54865107883 54876751831 :=
  .leaf slice bounds.1

end Direct300.S4713
