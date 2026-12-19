import Direct300.Schedule

namespace Direct300.S0370

def slice : Slice := ⟨1478630207, 1482430622, 4301033775, 4312694039, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 237526 := by decide +kernel

def plan : Schedule 1478630207 1482430622 4301033775 4312694039 :=
  .leaf slice bounds.1

end Direct300.S0370
