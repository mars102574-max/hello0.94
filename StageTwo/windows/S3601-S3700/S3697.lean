import Direct300.Schedule

namespace Direct300.S3697

def slice : Slice := ⟨13211436086, 13214844532, 43034140834, 43045785842, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213028 := by decide +kernel

def plan : Schedule 13211436086 13214844532 43034140834 43045785842 :=
  .leaf slice bounds.1

end Direct300.S3697
