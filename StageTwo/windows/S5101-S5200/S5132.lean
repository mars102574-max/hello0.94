import Direct300.Schedule

namespace Direct300.S5132

def slice : Slice := ⟨18065133431, 18068492608, 59743922686, 59755566633, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209949 := by decide +kernel

def plan : Schedule 18065133431 18068492608 59743922686 59755566633 :=
  .leaf slice bounds.1

end Direct300.S5132
