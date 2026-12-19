import Direct300.Schedule

namespace Direct300.S0597

def slice : Slice := ⟨2328810702, 2332514712, 6942396370, 6954028340, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231501 := by decide +kernel

def plan : Schedule 2328810702 2332514712 6942396370 6954028340 :=
  .leaf slice bounds.1

end Direct300.S0597
