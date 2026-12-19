import Direct300.Schedule

namespace Direct300.S4450

def slice : Slice := ⟨15767149544, 15770529835, 51802749191, 51814393138, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211269 := by decide +kernel

def plan : Schedule 15767149544 15770529835 51802749191 51814393138 :=
  .leaf slice bounds.1

end Direct300.S4450
