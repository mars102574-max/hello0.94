import Direct300.Schedule

namespace Direct300.S4899

def slice : Slice := ⟨17281650102, 17285016131, 57030882475, 57042526422, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210377 := by decide +kernel

def plan : Schedule 17281650102 17285016131 57030882475 57042526422 :=
  .leaf slice bounds.1

end Direct300.S4899
