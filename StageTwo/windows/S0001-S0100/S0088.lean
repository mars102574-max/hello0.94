import Direct300.Schedule

namespace Direct300.S0088

def slice : Slice := ⟨375927820, 379945680, 1011560676, 1023014952, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 251117 := by decide +kernel

def plan : Schedule 375927820 379945680 1011560676 1023014952 :=
  .leaf slice bounds.1

end Direct300.S0088
