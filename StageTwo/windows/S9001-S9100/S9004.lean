import Direct300.Schedule

namespace Direct300.S9004

def slice : Slice := ⟨30899686579, 30902964965, 104829294784, 104840938732, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204900 := by decide +kernel

def plan : Schedule 30899686579 30902964965 104829294784 104840938732 :=
  .leaf slice bounds.1

end Direct300.S9004
