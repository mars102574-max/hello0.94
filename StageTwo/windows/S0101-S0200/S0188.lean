import Direct300.Schedule

namespace Direct300.S0188

def slice : Slice := ⟨776450386, 780377952, 2178935828, 2190584341, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 245473 := by decide +kernel

def plan : Schedule 776450386 780377952 2178935828 2190584341 :=
  .leaf slice bounds.1

end Direct300.S0188
