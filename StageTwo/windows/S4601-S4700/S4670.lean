import Direct300.Schedule

namespace Direct300.S4670

def slice : Slice := ⟨16510021266, 16513394384, 54364418058, 54376062008, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210820 := by decide +kernel

def plan : Schedule 16510021266 16513394384 54364418058 54376062008 :=
  .leaf slice bounds.1

end Direct300.S4670
