import Direct300.Schedule

namespace Direct300.S6952

def slice : Slice := ⟨24136529659, 24139844738, 80935910604, 80947554553, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207193 := by decide +kernel

def plan : Schedule 24136529659 24139844738 80935910604 80947554553 :=
  .leaf slice bounds.1

end Direct300.S6952
