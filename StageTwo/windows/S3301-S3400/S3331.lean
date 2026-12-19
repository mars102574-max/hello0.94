import Direct300.Schedule

namespace Direct300.S3331

def slice : Slice := ⟨11961089724, 11964514027, 38772067383, 38783712389, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214019 := by decide +kernel

def plan : Schedule 11961089724 11964514027 38772067383 38783712389 :=
  .leaf slice bounds.1

end Direct300.S3331
