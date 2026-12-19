import Direct300.Schedule

namespace Direct300.S5277

def slice : Slice := ⟨18551917794, 18555272875, 61432295350, 61443939296, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209693 := by decide +kernel

def plan : Schedule 18551917794 18555272875 61432295350 61443939296 :=
  .leaf slice bounds.1

end Direct300.S5277
