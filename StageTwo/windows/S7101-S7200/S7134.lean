import Direct300.Schedule

namespace Direct300.S7134

def slice : Slice := ⟨24739537437, 24742848814, 83055109394, 83066753344, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206962 := by decide +kernel

def plan : Schedule 24739537437 24742848814 83055109394 83066753344 :=
  .leaf slice bounds.1

end Direct300.S7134
