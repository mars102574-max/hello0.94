import Direct300.Schedule

namespace Direct300.S8044

def slice : Slice := ⟨27744952555, 27748246838, 93651103354, 93662747304, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205893 := by decide +kernel

def plan : Schedule 27744952555 27748246838 93651103354 93662747304 :=
  .leaf slice bounds.1

end Direct300.S8044
