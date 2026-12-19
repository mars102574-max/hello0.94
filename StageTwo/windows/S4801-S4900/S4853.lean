import Direct300.Schedule

namespace Direct300.S4853

def slice : Slice := ⟨17126780032, 17130147456, 56495260802, 56506904751, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210464 := by decide +kernel

def plan : Schedule 17126780032 17130147456 56495260802 56506904751 :=
  .leaf slice bounds.1

end Direct300.S4853
