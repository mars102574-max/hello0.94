import Direct300.Schedule

namespace Direct300.S0566

def slice : Slice := ⟨2213835501, 2217549032, 6581805311, 6593437283, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 232096 := by decide +kernel

def plan : Schedule 2213835501 2217549032 6581805311 6593437283 :=
  .leaf slice bounds.1

end Direct300.S0566
