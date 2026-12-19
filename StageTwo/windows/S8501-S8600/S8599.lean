import Direct300.Schedule

namespace Direct300.S8599

def slice : Slice := ⟨29570637277, 29573922135, 100113495274, 100125139225, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205304 := by decide +kernel

def plan : Schedule 29570637277 29573922135 100113495274 100125139225 :=
  .leaf slice bounds.1

end Direct300.S8599
