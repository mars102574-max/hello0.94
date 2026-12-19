import Direct300.Schedule

namespace Direct300.S3137

def slice : Slice := ⟨11295888142, 11299321639, 36512935552, 36524580561, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214594 := by decide +kernel

def plan : Schedule 11295888142 11299321639 36512935552 36524580561 :=
  .leaf slice bounds.1

end Direct300.S3137
