import Direct300.Schedule

namespace Direct300.S2868

def slice : Slice := ⟨10370441181, 10373888504, 33380428014, 33392073024, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215458 := by decide +kernel

def plan : Schedule 10370441181 10373888504 33380428014 33392073024 :=
  .leaf slice bounds.1

end Direct300.S2868
