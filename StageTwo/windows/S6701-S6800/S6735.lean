import Direct300.Schedule

namespace Direct300.S6735

def slice : Slice := ⟨23416663909, 23419983542, 78409173582, 78420817530, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207478 := by decide +kernel

def plan : Schedule 23416663909 23419983542 78409173582 78420817530 :=
  .leaf slice bounds.1

end Direct300.S6735
