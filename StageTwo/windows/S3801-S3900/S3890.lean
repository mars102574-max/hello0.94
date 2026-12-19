import Direct300.Schedule

namespace Direct300.S3890

def slice : Slice := ⟨13868521254, 13871922011, 45281627652, 45293272659, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212548 := by decide +kernel

def plan : Schedule 13868521254 13871922011 45281627652 45293272659 :=
  .leaf slice bounds.1

end Direct300.S3890
