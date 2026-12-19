import Direct300.Schedule

namespace Direct300.S4773

def slice : Slice := ⟨16857286790, 16860656674, 55563744848, 55575388798, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210618 := by decide +kernel

def plan : Schedule 16857286790 16860656674 55563744848 55575388798 :=
  .leaf slice bounds.1

end Direct300.S4773
