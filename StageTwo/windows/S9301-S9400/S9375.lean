import Direct300.Schedule

namespace Direct300.S9375

def slice : Slice := ⟨32114913867, 32118186597, 109149200012, 109160843962, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204546 := by decide +kernel

def plan : Schedule 32114913867 32118186597 109149200012 109160843962 :=
  .leaf slice bounds.1

end Direct300.S9375
