import Direct300.Schedule

namespace Direct300.S9376

def slice : Slice := ⟨32118186597, 32121459312, 109160843962, 109172487911, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204545 := by decide +kernel

def plan : Schedule 32118186597 32121459312 109160843962 109172487911 :=
  .leaf slice bounds.1

end Direct300.S9376
