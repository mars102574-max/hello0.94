import Direct300.Schedule

namespace Direct300.S3782

def slice : Slice := ⟨13501008983, 13504413991, 44023966632, 44035611643, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212813 := by decide +kernel

def plan : Schedule 13501008983 13504413991 44023966632 44035611643 :=
  .leaf slice bounds.1

end Direct300.S3782
