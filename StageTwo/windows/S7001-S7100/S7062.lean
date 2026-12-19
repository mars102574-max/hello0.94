import Direct300.Schedule

namespace Direct300.S7062

def slice : Slice := ⟨24501065390, 24504378219, 82216745038, 82228388987, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207052 := by decide +kernel

def plan : Schedule 24501065390 24504378219 82216745038 82228388987 :=
  .leaf slice bounds.1

end Direct300.S7062
