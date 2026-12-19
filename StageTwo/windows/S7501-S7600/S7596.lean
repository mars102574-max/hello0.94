import Direct300.Schedule

namespace Direct300.S7596

def slice : Slice := ⟨26267305709, 26270608129, 88434614022, 88446257968, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206402 := by decide +kernel

def plan : Schedule 26267305709 26270608129 88434614022 88446257968 :=
  .leaf slice bounds.1

end Direct300.S7596
