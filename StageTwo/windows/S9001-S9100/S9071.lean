import Direct300.Schedule

namespace Direct300.S9071

def slice : Slice := ⟨31119304115, 31122581461, 105609439396, 105621083342, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204835 := by decide +kernel

def plan : Schedule 31119304115 31122581461 105609439396 105621083342 :=
  .leaf slice bounds.1

end Direct300.S9071
