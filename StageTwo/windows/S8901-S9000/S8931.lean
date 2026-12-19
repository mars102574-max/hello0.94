import Direct300.Schedule

namespace Direct300.S8931

def slice : Slice := ⟨30660322134, 30663601663, 103979286478, 103990930426, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204971 := by decide +kernel

def plan : Schedule 30660322134 30663601663 103979286478 103990930426 :=
  .leaf slice bounds.1

end Direct300.S8931
