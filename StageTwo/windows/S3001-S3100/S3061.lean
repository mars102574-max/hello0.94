import Direct300.Schedule

namespace Direct300.S3061

def slice : Slice := ⟨11034797804, 11038235073, 35627914834, 35639559846, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214830 := by decide +kernel

def plan : Schedule 11034797804 11038235073 35627914834 35639559846 :=
  .leaf slice bounds.1

end Direct300.S3061
