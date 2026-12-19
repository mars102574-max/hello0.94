import Direct300.Schedule

namespace Direct300.S3903

def slice : Slice := ⟨13912728083, 13916128338, 45433012772, 45444657784, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212516 := by decide +kernel

def plan : Schedule 13912728083 13916128338 45433012772 45444657784 :=
  .leaf slice bounds.1

end Direct300.S3903
