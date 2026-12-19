import Direct300.Schedule

namespace Direct300.S4349

def slice : Slice := ⟨15425559394, 15428943418, 50626686980, 50638331990, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211502 := by decide +kernel

def plan : Schedule 15425559394 15428943418 50626686980 50638331990 :=
  .leaf slice bounds.1

end Direct300.S4349
