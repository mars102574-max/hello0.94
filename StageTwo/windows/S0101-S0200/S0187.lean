import Direct300.Schedule

namespace Direct300.S0187

def slice : Slice := ⟨772521753, 776450386, 2167287313, 2178935828, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 245540 := by decide +kernel

def plan : Schedule 772521753 776450386 2167287313 2178935828 :=
  .leaf slice bounds.1

end Direct300.S0187
