import Direct300.Schedule

namespace Direct300.S3270

def slice : Slice := ⟨11752119859, 11755546990, 38061721804, 38073366817, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 214196 := by decide +kernel

def plan : Schedule 11752119859 11755546990 38061721804 38073366817 :=
  .leaf slice bounds.1

end Direct300.S3270
