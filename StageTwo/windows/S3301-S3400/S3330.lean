import Direct300.Schedule

namespace Direct300.S3330

def slice : Slice := ⟨11957665374, 11961089724, 38760422372, 38772067383, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214022 := by decide +kernel

def plan : Schedule 11957665374 11961089724 38760422372 38772067383 :=
  .leaf slice bounds.1

end Direct300.S3330
