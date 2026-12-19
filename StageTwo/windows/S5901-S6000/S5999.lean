import Direct300.Schedule

namespace Direct300.S5999

def slice : Slice := ⟨20967379854, 20970716211, 69839226821, 69850870770, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208523 := by decide +kernel

def plan : Schedule 20967379854 20970716211 69839226821 69850870770 :=
  .leaf slice bounds.1

end Direct300.S5999
