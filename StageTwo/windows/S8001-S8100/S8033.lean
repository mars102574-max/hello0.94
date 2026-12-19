import Direct300.Schedule

namespace Direct300.S8033

def slice : Slice := ⟨27708714278, 27712008755, 93523019910, 93534663859, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205905 := by decide +kernel

def plan : Schedule 27708714278 27712008755 93523019910 93534663859 :=
  .leaf slice bounds.1

end Direct300.S8033
