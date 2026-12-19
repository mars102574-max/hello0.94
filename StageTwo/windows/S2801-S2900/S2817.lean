import Direct300.Schedule

namespace Direct300.S2817

def slice : Slice := ⟨10194555668, 10198005771, 32786532534, 32798177544, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215632 := by decide +kernel

def plan : Schedule 10194555668 10198005771 32786532534 32798177544 :=
  .leaf slice bounds.1

end Direct300.S2817
