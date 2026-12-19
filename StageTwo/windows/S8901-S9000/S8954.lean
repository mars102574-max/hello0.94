import Direct300.Schedule

namespace Direct300.S8954

def slice : Slice := ⟨30735747336, 30739026504, 104247097315, 104258741264, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204948 := by decide +kernel

def plan : Schedule 30735747336 30739026504 104247097315 104258741264 :=
  .leaf slice bounds.1

end Direct300.S8954
