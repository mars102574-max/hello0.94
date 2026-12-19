import Direct300.Schedule

namespace Direct300.S3284

def slice : Slice := ⟨11800095431, 11803521907, 38224751939, 38236396947, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214155 := by decide +kernel

def plan : Schedule 11800095431 11803521907 38224751939 38236396947 :=
  .leaf slice bounds.1

end Direct300.S3284
