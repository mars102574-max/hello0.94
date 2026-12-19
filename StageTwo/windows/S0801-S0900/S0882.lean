import Direct300.Schedule

namespace Direct300.S0882

def slice : Slice := ⟨3374069749, 3377705489, 10257507712, 10269139682, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227234 := by decide +kernel

def plan : Schedule 3374069749 3377705489 10257507712 10269139682 :=
  .leaf slice bounds.1

end Direct300.S0882
