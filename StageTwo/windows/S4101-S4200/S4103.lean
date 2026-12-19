import Direct300.Schedule

namespace Direct300.S4103

def slice : Slice := ⟨14592024458, 14595417198, 47762014659, 47773659669, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212047 := by decide +kernel

def plan : Schedule 14592024458 14595417198 47762014659 47773659669 :=
  .leaf slice bounds.1

end Direct300.S4103
