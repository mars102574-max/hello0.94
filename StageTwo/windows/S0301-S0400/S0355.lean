import Direct300.Schedule

namespace Direct300.S0355

def slice : Slice := ⟨1421562292, 1425370473, 4126129779, 4137790047, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 238012 := by decide +kernel

def plan : Schedule 1421562292 1425370473 4126129779 4137790047 :=
  .leaf slice bounds.1

end Direct300.S0355
