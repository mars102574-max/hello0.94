import Direct300.Schedule

namespace Direct300.S7508

def slice : Slice := ⟨25976618985, 25979923065, 87409946474, 87421590422, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206505 := by decide +kernel

def plan : Schedule 25976618985 25979923065 87409946474 87421590422 :=
  .leaf slice bounds.1

end Direct300.S7508
