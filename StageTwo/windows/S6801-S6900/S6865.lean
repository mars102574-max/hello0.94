import Direct300.Schedule

namespace Direct300.S6865

def slice : Slice := ⟨23848038438, 23851355324, 79922887005, 79934530953, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207306 := by decide +kernel

def plan : Schedule 23848038438 23851355324 79922887005 79934530953 :=
  .leaf slice bounds.1

end Direct300.S6865
