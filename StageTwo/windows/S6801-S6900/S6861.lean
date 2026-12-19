import Direct300.Schedule

namespace Direct300.S6861

def slice : Slice := ⟨23834770684, 23838087654, 79876311207, 79887955158, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207311 := by decide +kernel

def plan : Schedule 23834770684 23838087654 79876311207 79887955158 :=
  .leaf slice bounds.1

end Direct300.S6861
