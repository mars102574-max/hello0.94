import Direct300.Schedule

namespace Direct300.S5916

def slice : Slice := ⟨20690377405, 20693715787, 68872779018, 68884422969, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208649 := by decide +kernel

def plan : Schedule 20690377405 20693715787 68872779018 68884422969 :=
  .leaf slice bounds.1

end Direct300.S5916
