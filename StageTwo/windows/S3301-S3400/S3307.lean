import Direct300.Schedule

namespace Direct300.S3307

def slice : Slice := ⟨11878892634, 11882318043, 38492587156, 38504232165, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214089 := by decide +kernel

def plan : Schedule 11878892634 11882318043 38492587156 38504232165 :=
  .leaf slice bounds.1

end Direct300.S3307
