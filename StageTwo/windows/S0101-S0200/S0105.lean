import Direct300.Schedule

namespace Direct300.S0105

def slice : Slice := ⟨445845571, 450000000, 1211801768, 1223757714, 11955946⟩

theorem bounds : slice.Valid ∧ slice.pages = 259652 := by decide +kernel

def plan : Schedule 445845571 450000000 1211801768 1223757714 :=
  .leaf slice bounds.1

end Direct300.S0105
