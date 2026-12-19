import Direct300.Schedule

namespace Direct300.S1980

def slice : Slice := ⟨7285034196, 7288539834, 23039659644, 23051304654, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219103 := by decide +kernel

def plan : Schedule 7285034196 7288539834 23039659644 23051304654 :=
  .leaf slice bounds.1

end Direct300.S1980
