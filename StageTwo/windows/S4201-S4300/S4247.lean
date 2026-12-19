import Direct300.Schedule

namespace Direct300.S4247

def slice : Slice := ⟨15080207068, 15083594639, 49438896018, 49450541028, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211724 := by decide +kernel

def plan : Schedule 15080207068 15083594639 49438896018 49450541028 :=
  .leaf slice bounds.1

end Direct300.S4247
