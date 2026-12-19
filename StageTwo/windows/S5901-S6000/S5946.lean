import Direct300.Schedule

namespace Direct300.S5946

def slice : Slice := ⟨20790518178, 20793855825, 69222097499, 69233741451, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208603 := by decide +kernel

def plan : Schedule 20790518178 20793855825 69222097499 69233741451 :=
  .leaf slice bounds.1

end Direct300.S5946
