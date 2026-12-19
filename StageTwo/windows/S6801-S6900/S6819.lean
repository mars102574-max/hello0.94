import Direct300.Schedule

namespace Direct300.S6819

def slice : Slice := ⟨23695439007, 23698756859, 79387265331, 79398909281, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207366 := by decide +kernel

def plan : Schedule 23695439007 23698756859 79387265331 79398909281 :=
  .leaf slice bounds.1

end Direct300.S6819
