import Direct300.Schedule

namespace Direct300.S6563

def slice : Slice := ⟨22845366324, 22848689682, 76406414283, 76418058234, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207710 := by decide +kernel

def plan : Schedule 22845366324 22848689682 76406414283 76418058234 :=
  .leaf slice bounds.1

end Direct300.S6563
