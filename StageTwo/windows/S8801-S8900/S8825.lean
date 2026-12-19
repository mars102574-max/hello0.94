import Direct300.Schedule

namespace Direct300.S8825

def slice : Slice := ⟨30312602462, 30315883669, 102745027841, 102756671791, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205076 := by decide +kernel

def plan : Schedule 30312602462 30315883669 102745027841 102756671791 :=
  .leaf slice bounds.1

end Direct300.S8825
