import Direct300.Schedule

namespace Direct300.S0121

def slice : Slice := ⟨510483210, 514500892, 1398485418, 1410133932, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 251106 := by decide +kernel

def plan : Schedule 510483210 514500892 1398485418 1410133932 :=
  .leaf slice bounds.1

end Direct300.S0121
