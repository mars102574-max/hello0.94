import Direct300.Schedule

namespace Direct300.S7690

def slice : Slice := ⟨26577651708, 26580952379, 89529145264, 89540789214, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206292 := by decide +kernel

def plan : Schedule 26577651708 26580952379 89529145264 89540789214 :=
  .leaf slice bounds.1

end Direct300.S7690
