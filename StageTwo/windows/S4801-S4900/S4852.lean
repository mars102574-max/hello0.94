import Direct300.Schedule

namespace Direct300.S4852

def slice : Slice := ⟨17123412577, 17126780032, 56483616850, 56495260802, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210466 := by decide +kernel

def plan : Schedule 17123412577 17126780032 56483616850 56495260802 :=
  .leaf slice bounds.1

end Direct300.S4852
