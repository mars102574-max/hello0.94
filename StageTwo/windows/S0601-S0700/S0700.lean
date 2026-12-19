import Direct300.Schedule

namespace Direct300.S0700

def slice : Slice := ⟨2708846603, 2712522473, 8140489241, 8152121210, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229742 := by decide +kernel

def plan : Schedule 2708846603 2712522473 8140489241 8152121210 :=
  .leaf slice bounds.1

end Direct300.S0700
