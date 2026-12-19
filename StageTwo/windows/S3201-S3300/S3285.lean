import Direct300.Schedule

namespace Direct300.S3285

def slice : Slice := ⟨11803521907, 11806948337, 38236396947, 38248041956, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214152 := by decide +kernel

def plan : Schedule 11803521907 11806948337 38236396947 38248041956 :=
  .leaf slice bounds.1

end Direct300.S3285
