import Direct300.Schedule

namespace Direct300.S3030

def slice : Slice := ⟨10928217445, 10931656281, 35266919543, 35278564551, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214928 := by decide +kernel

def plan : Schedule 10928217445 10931656281 35266919543 35278564551 :=
  .leaf slice bounds.1

end Direct300.S3030
