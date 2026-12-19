import Direct300.Schedule

namespace Direct300.S3080

def slice : Slice := ⟨11100097324, 11103533640, 35849170016, 35860815024, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214770 := by decide +kernel

def plan : Schedule 11100097324 11103533640 35849170016 35860815024 :=
  .leaf slice bounds.1

end Direct300.S3080
