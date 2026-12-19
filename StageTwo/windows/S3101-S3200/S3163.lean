import Direct300.Schedule

namespace Direct300.S3163

def slice : Slice := ⟨11385143198, 11388575428, 36815705796, 36827350807, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214515 := by decide +kernel

def plan : Schedule 11385143198 11388575428 36815705796 36827350807 :=
  .leaf slice bounds.1

end Direct300.S3163
