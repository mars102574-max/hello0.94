import Direct300.Schedule

namespace Direct300.S6606

def slice : Slice := ⟨22988250919, 22991573335, 76907104109, 76918748056, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207651 := by decide +kernel

def plan : Schedule 22988250919 22991573335 76907104109 76918748056 :=
  .leaf slice bounds.1

end Direct300.S6606
