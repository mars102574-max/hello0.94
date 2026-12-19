import Direct300.Schedule

namespace Direct300.S3615

def slice : Slice := ⟨12931802979, 12935214825, 42079250059, 42090895067, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213241 := by decide +kernel

def plan : Schedule 12931802979 12935214825 42079250059 42090895067 :=
  .leaf slice bounds.1

end Direct300.S3615
