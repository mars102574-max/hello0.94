import Direct300.Schedule

namespace Direct300.S0992

def slice : Slice := ⟨3772882997, 3776498654, 11537024368, 11548656340, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 225979 := by decide +kernel

def plan : Schedule 3772882997 3776498654 11537024368 11548656340 :=
  .leaf slice bounds.1

end Direct300.S0992
