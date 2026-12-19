import Direct300.Schedule

namespace Direct300.S7689

def slice : Slice := ⟨26574351019, 26577651708, 89517501317, 89529145264, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206294 := by decide +kernel

def plan : Schedule 26574351019 26577651708 89517501317 89529145264 :=
  .leaf slice bounds.1

end Direct300.S7689
