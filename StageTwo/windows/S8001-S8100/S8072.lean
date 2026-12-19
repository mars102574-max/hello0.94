import Direct300.Schedule

namespace Direct300.S8072

def slice : Slice := ⟨27837185831, 27840479622, 93977133937, 93988777887, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205862 := by decide +kernel

def plan : Schedule 27837185831 27840479622 93977133937 93988777887 :=
  .leaf slice bounds.1

end Direct300.S8072
