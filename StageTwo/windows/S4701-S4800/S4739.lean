import Direct300.Schedule

namespace Direct300.S4739

def slice : Slice := ⟨16742692233, 16746063176, 55167850568, 55179494518, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210684 := by decide +kernel

def plan : Schedule 16742692233 16746063176 55167850568 55179494518 :=
  .leaf slice bounds.1

end Direct300.S4739
