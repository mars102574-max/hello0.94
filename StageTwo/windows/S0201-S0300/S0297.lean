import Direct300.Schedule

namespace Direct300.S0297

def slice : Slice := ⟨1199721832, 1203563844, 3449834335, 3461494603, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 240126 := by decide +kernel

def plan : Schedule 1199721832 1203563844 3449834335 3461494603 :=
  .leaf slice bounds.1

end Direct300.S0297
