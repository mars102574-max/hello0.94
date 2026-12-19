import Direct300.Schedule

namespace Direct300.S3763

def slice : Slice := ⟨13436306235, 13439712003, 43802711456, 43814356462, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212861 := by decide +kernel

def plan : Schedule 13436306235 13439712003 43802711456 43814356462 :=
  .leaf slice bounds.1

end Direct300.S3763
