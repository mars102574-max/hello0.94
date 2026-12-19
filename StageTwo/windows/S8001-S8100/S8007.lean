import Direct300.Schedule

namespace Direct300.S8007

def slice : Slice := ⟨27623051680, 27626346617, 93220277225, 93231921177, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205934 := by decide +kernel

def plan : Schedule 27623051680 27626346617 93220277225 93231921177 :=
  .leaf slice bounds.1

end Direct300.S8007
