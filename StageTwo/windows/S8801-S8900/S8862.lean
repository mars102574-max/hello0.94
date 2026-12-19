import Direct300.Schedule

namespace Direct300.S8862

def slice : Slice := ⟨30433996525, 30437277144, 103175853967, 103187497917, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205039 := by decide +kernel

def plan : Schedule 30433996525 30437277144 103175853967 103187497917 :=
  .leaf slice bounds.1

end Direct300.S8862
