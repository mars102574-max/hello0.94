import Direct300.Schedule

namespace Direct300.S7178

def slice : Slice := ⟨24885219085, 24888529582, 83567443168, 83579087117, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206907 := by decide +kernel

def plan : Schedule 24885219085 24888529582 83567443168 83579087117 :=
  .leaf slice bounds.1

end Direct300.S7178
