import Direct300.Schedule

namespace Direct300.S0959

def slice : Slice := ⟨3653469014, 3657090429, 11153169373, 11164801341, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226339 := by decide +kernel

def plan : Schedule 3653469014 3657090429 11153169373 11164801341 :=
  .leaf slice bounds.1

end Direct300.S0959
