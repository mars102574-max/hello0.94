import Direct300.Schedule

namespace Direct300.S3760

def slice : Slice := ⟨13426088687, 13429494576, 43767776426, 43779421434, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212869 := by decide +kernel

def plan : Schedule 13426088687 13429494576 43767776426 43779421434 :=
  .leaf slice bounds.1

end Direct300.S3760
