import Direct300.Schedule

namespace Direct300.S3090

def slice : Slice := ⟨11134458240, 11137894057, 35965620110, 35977265118, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214739 := by decide +kernel

def plan : Schedule 11134458240 11137894057 35965620110 35977265118 :=
  .leaf slice bounds.1

end Direct300.S3090
