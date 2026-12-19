import Direct300.Schedule

namespace Direct300.S6040

def slice : Slice := ⟨21104150689, 21107486057, 70316628746, 70328272694, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208461 := by decide +kernel

def plan : Schedule 21104150689 21107486057 70316628746 70328272694 :=
  .leaf slice bounds.1

end Direct300.S6040
