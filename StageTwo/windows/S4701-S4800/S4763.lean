import Direct300.Schedule

namespace Direct300.S4763

def slice : Slice := ⟨16823586245, 16826956439, 55447305356, 55458949304, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210638 := by decide +kernel

def plan : Schedule 16823586245 16826956439 55447305356 55458949304 :=
  .leaf slice bounds.1

end Direct300.S4763
