import Direct300.Schedule

namespace Direct300.S8470

def slice : Slice := ⟨29146752523, 29150039511, 98611425802, 98623069750, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205437 := by decide +kernel

def plan : Schedule 29146752523 29150039511 98611425802 98623069750 :=
  .leaf slice bounds.1

end Direct300.S8470
