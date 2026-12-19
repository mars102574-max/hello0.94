import Direct300.Schedule

namespace Direct300.S3565

def slice : Slice := ⟨12761156902, 12764570862, 41496999587, 41508644596, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213373 := by decide +kernel

def plan : Schedule 12761156902 12764570862 41496999587 41508644596 :=
  .leaf slice bounds.1

end Direct300.S3565
