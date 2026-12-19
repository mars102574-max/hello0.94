import Direct300.Schedule

namespace Direct300.S5909

def slice : Slice := ⟨20667008046, 20670346600, 68791271373, 68802915323, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208660 := by decide +kernel

def plan : Schedule 20667008046 20670346600 68791271373 68802915323 :=
  .leaf slice bounds.1

end Direct300.S5909
