import Direct300.Schedule

namespace Direct300.S5797

def slice : Slice := ⟨20292933233, 20296274572, 67487149039, 67498792991, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208834 := by decide +kernel

def plan : Schedule 20292933233 20296274572 67487149039 67498792991 :=
  .leaf slice bounds.1

end Direct300.S5797
