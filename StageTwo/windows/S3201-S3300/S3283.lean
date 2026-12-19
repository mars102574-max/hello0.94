import Direct300.Schedule

namespace Direct300.S3283

def slice : Slice := ⟨11796668908, 11800095431, 38213106930, 38224751939, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214158 := by decide +kernel

def plan : Schedule 11796668908 11800095431 38213106930 38224751939 :=
  .leaf slice bounds.1

end Direct300.S3283
