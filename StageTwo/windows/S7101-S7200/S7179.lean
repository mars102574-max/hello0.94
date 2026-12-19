import Direct300.Schedule

namespace Direct300.S7179

def slice : Slice := ⟨24888529582, 24891840060, 83579087117, 83590731068, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206905 := by decide +kernel

def plan : Schedule 24888529582 24891840060 83579087117 83590731068 :=
  .leaf slice bounds.1

end Direct300.S7179
