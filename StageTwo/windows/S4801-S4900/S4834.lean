import Direct300.Schedule

namespace Direct300.S4834

def slice : Slice := ⟨17062793179, 17066161183, 56274025763, 56285669712, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210501 := by decide +kernel

def plan : Schedule 17062793179 17066161183 56274025763 56285669712 :=
  .leaf slice bounds.1

end Direct300.S4834
