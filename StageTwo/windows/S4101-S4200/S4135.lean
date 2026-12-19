import Direct300.Schedule

namespace Direct300.S4135

def slice : Slice := ⟨14700574032, 14703965606, 48134654962, 48146299972, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211974 := by decide +kernel

def plan : Schedule 14700574032 14703965606 48134654962 48146299972 :=
  .leaf slice bounds.1

end Direct300.S4135
