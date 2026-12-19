import Direct300.Schedule

namespace Direct300.S3833

def slice : Slice := ⟨13674613663, 13678016648, 44617862113, 44629507125, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212687 := by decide +kernel

def plan : Schedule 13674613663 13678016648 44617862113 44629507125 :=
  .leaf slice bounds.1

end Direct300.S3833
