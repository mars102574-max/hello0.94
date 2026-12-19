import Direct300.Schedule

namespace Direct300.S0481

def slice : Slice := ⟨1896960359, 1900703239, 5593087895, 5604719864, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233930 := by decide +kernel

def plan : Schedule 1896960359 1900703239 5593087895 5604719864 :=
  .leaf slice bounds.1

end Direct300.S0481
