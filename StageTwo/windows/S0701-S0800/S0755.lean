import Direct300.Schedule

namespace Direct300.S0755

def slice : Slice := ⟨2910657310, 2914319952, 8780247571, 8791879539, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228916 := by decide +kernel

def plan : Schedule 2910657310 2914319952 8780247571 8791879539 :=
  .leaf slice bounds.1

end Direct300.S0755
