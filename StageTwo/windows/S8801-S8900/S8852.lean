import Direct300.Schedule

namespace Direct300.S8852

def slice : Slice := ⟨30401189464, 30404470241, 103059414475, 103071058423, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205049 := by decide +kernel

def plan : Schedule 30401189464 30404470241 103059414475 103071058423 :=
  .leaf slice bounds.1

end Direct300.S8852
