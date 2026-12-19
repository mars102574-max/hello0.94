import Direct300.Schedule

namespace Direct300.S3761

def slice : Slice := ⟨13429494576, 13432900426, 43779421434, 43791066446, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212866 := by decide +kernel

def plan : Schedule 13429494576 13432900426 43779421434 43791066446 :=
  .leaf slice bounds.1

end Direct300.S3761
