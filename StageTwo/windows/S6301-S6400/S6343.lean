import Direct300.Schedule

namespace Direct300.S6343

def slice : Slice := ⟨22113687214, 22117015492, 73844745416, 73856389363, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208018 := by decide +kernel

def plan : Schedule 22113687214 22117015492 73844745416 73856389363 :=
  .leaf slice bounds.1

end Direct300.S6343
