import Direct300.Schedule

namespace Direct300.S1825

def slice : Slice := ⟨6740654299, 6744173027, 21234683182, 21246328192, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219921 := by decide +kernel

def plan : Schedule 6740654299 6744173027 21234683182 21246328192 :=
  .leaf slice bounds.1

end Direct300.S1825
