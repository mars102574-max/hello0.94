import Direct300.Schedule

namespace Direct300.S3678

def slice : Slice := ⟨13146667812, 13150077038, 42812885654, 42824530661, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213077 := by decide +kernel

def plan : Schedule 13146667812 13150077038 42812885654 42824530661 :=
  .leaf slice bounds.1

end Direct300.S3678
