import Direct300.Schedule

namespace Direct300.S8073

def slice : Slice := ⟨27840479622, 27843773395, 93988777887, 94000421835, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205861 := by decide +kernel

def plan : Schedule 27840479622 27843773395 93988777887 94000421835 :=
  .leaf slice bounds.1

end Direct300.S8073
