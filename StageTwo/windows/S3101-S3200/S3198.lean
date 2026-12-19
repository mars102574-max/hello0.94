import Direct300.Schedule

namespace Direct300.S3198

def slice : Slice := ⟨11505242474, 11508673015, 37223281128, 37234926137, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214409 := by decide +kernel

def plan : Schedule 11505242474 11508673015 37223281128 37234926137 :=
  .leaf slice bounds.1

end Direct300.S3198
