import Direct300.Schedule

namespace Direct300.S3054

def slice : Slice := ⟨11010735516, 11014173137, 35546399770, 35558044779, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214852 := by decide +kernel

def plan : Schedule 11010735516 11014173137 35546399770 35558044779 :=
  .leaf slice bounds.1

end Direct300.S3054
