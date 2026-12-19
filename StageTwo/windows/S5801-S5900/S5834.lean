import Direct300.Schedule

namespace Direct300.S5834

def slice : Slice := ⟨20416546063, 20419886475, 67917975168, 67929619118, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208776 := by decide +kernel

def plan : Schedule 20416546063 20419886475 67917975168 67929619118 :=
  .leaf slice bounds.1

end Direct300.S5834
