import Direct300.Schedule

namespace Direct300.S1474

def slice : Slice := ⟨5499699643, 5503253131, 17147284872, 17158929882, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222093 := by decide +kernel

def plan : Schedule 5499699643 5503253131 17147284872 17158929882 :=
  .leaf slice bounds.1

end Direct300.S1474
