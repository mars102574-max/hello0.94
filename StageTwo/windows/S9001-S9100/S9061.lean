import Direct300.Schedule

namespace Direct300.S9061

def slice : Slice := ⟨31086529798, 31089807299, 105492999899, 105504643848, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204844 := by decide +kernel

def plan : Schedule 31086529798 31089807299 105492999899 105504643848 :=
  .leaf slice bounds.1

end Direct300.S9061
