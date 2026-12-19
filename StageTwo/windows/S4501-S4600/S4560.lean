import Direct300.Schedule

namespace Direct300.S4560

def slice : Slice := ⟨16138782702, 16142159359, 53083583625, 53095227573, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211042 := by decide +kernel

def plan : Schedule 16138782702 16142159359 53083583625 53095227573 :=
  .leaf slice bounds.1

end Direct300.S4560
