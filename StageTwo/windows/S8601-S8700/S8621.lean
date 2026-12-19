import Direct300.Schedule

namespace Direct300.S8621

def slice : Slice := ⟨29642900364, 29646184861, 100369662163, 100381306109, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205282 := by decide +kernel

def plan : Schedule 29642900364 29646184861 100369662163 100381306109 :=
  .leaf slice bounds.1

end Direct300.S8621
