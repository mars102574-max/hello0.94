import Direct300.Schedule

namespace Direct300.S1809

def slice : Slice := ⟨6684342599, 6687862747, 21048363031, 21060008041, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220010 := by decide +kernel

def plan : Schedule 6684342599 6687862747 21048363031 21060008041 :=
  .leaf slice bounds.1

end Direct300.S1809
