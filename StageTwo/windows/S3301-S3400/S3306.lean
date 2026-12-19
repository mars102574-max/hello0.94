import Direct300.Schedule

namespace Direct300.S3306

def slice : Slice := ⟨11875467178, 11878892634, 38480942144, 38492587156, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214091 := by decide +kernel

def plan : Schedule 11875467178 11878892634 38480942144 38492587156 :=
  .leaf slice bounds.1

end Direct300.S3306
