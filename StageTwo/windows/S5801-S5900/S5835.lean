import Direct300.Schedule

namespace Direct300.S5835

def slice : Slice := ⟨20419886475, 20423226862, 67929619118, 67941263067, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208775 := by decide +kernel

def plan : Schedule 20419886475 20423226862 67929619118 67941263067 :=
  .leaf slice bounds.1

end Direct300.S5835
