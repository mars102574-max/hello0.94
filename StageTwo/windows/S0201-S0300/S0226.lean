import Direct300.Schedule

namespace Direct300.S0226

def slice : Slice := ⟨925125569, 929020567, 2621955430, 2633615695, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 243438 := by decide +kernel

def plan : Schedule 925125569 929020567 2621955430 2633615695 :=
  .leaf slice bounds.1

end Direct300.S0226
