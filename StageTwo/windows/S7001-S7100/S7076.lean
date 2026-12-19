import Direct300.Schedule

namespace Direct300.S7076

def slice : Slice := ⟨24547443154, 24550755699, 82379760331, 82391404278, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207035 := by decide +kernel

def plan : Schedule 24547443154 24550755699 82379760331 82391404278 :=
  .leaf slice bounds.1

end Direct300.S7076
