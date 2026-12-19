import Direct300.Schedule

namespace Direct300.S3302

def slice : Slice := ⟨11861764894, 11865190535, 38434362106, 38446007118, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214103 := by decide +kernel

def plan : Schedule 11861764894 11865190535 38434362106 38446007118 :=
  .leaf slice bounds.1

end Direct300.S3302
