import Direct300.Schedule

namespace Direct300.S6920

def slice : Slice := ⟨24030436214, 24033751955, 80563304221, 80574948170, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207234 := by decide +kernel

def plan : Schedule 24030436214 24033751955 80563304221 80574948170 :=
  .leaf slice bounds.1

end Direct300.S6920
