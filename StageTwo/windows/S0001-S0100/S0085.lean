import Direct300.Schedule

namespace Direct300.S0085

def slice : Slice := ⟨363859720, 367884871, 977197848, 988652125, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 251572 := by decide +kernel

def plan : Schedule 363859720 367884871 977197848 988652125 :=
  .leaf slice bounds.1

end Direct300.S0085
