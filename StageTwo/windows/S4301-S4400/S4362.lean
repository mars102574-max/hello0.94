import Direct300.Schedule

namespace Direct300.S4362

def slice : Slice := ⟨15469549028, 15472932606, 50778072103, 50789717111, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211474 := by decide +kernel

def plan : Schedule 15469549028 15472932606 50778072103 50789717111 :=
  .leaf slice bounds.1

end Direct300.S4362
