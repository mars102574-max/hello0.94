import Direct300.Schedule

namespace Direct300.S8034

def slice : Slice := ⟨27712008755, 27715303215, 93534663859, 93546307811, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205904 := by decide +kernel

def plan : Schedule 27712008755 27715303215 93534663859 93546307811 :=
  .leaf slice bounds.1

end Direct300.S8034
