import Direct300.Schedule

namespace Direct300.S6575

def slice : Slice := ⟨22885245167, 22888568262, 76546141675, 76557785627, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207694 := by decide +kernel

def plan : Schedule 22885245167 22888568262 76546141675 76557785627 :=
  .leaf slice bounds.1

end Direct300.S6575
