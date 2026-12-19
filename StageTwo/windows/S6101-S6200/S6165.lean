import Direct300.Schedule

namespace Direct300.S6165

def slice : Slice := ⟨21520886850, 21524219247, 71772122421, 71783766368, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208275 := by decide +kernel

def plan : Schedule 21520886850 21524219247 71772122421 71783766368 :=
  .leaf slice bounds.1

end Direct300.S6165
