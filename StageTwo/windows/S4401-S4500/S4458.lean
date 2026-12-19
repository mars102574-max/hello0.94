import Direct300.Schedule

namespace Direct300.S4458

def slice : Slice := ⟨15794190942, 15797570966, 51895900787, 51907544735, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211252 := by decide +kernel

def plan : Schedule 15794190942 15797570966 51895900787 51907544735 :=
  .leaf slice bounds.1

end Direct300.S4458
