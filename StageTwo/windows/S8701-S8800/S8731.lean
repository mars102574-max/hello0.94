import Direct300.Schedule

namespace Direct300.S8731

def slice : Slice := ⟨30004097614, 30007380327, 101650496596, 101662140546, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205170 := by decide +kernel

def plan : Schedule 30004097614 30007380327 101650496596 101662140546 :=
  .leaf slice bounds.1

end Direct300.S8731
