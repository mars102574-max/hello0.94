import Direct300.Schedule

namespace Direct300.S5131

def slice : Slice := ⟨18061774224, 18065133431, 59732278734, 59743922686, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209951 := by decide +kernel

def plan : Schedule 18061774224 18065133431 59732278734 59743922686 :=
  .leaf slice bounds.1

end Direct300.S5131
