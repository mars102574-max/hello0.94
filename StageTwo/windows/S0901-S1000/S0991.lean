import Direct300.Schedule

namespace Direct300.S0991

def slice : Slice := ⟨3769267170, 3772882997, 11525392401, 11537024368, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225990 := by decide +kernel

def plan : Schedule 3769267170 3772882997 11525392401 11537024368 :=
  .leaf slice bounds.1

end Direct300.S0991
