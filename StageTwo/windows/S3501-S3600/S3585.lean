import Direct300.Schedule

namespace Direct300.S3585

def slice : Slice := ⟨12829428028, 12832841138, 41729899777, 41741544784, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213320 := by decide +kernel

def plan : Schedule 12829428028 12832841138 41729899777 41741544784 :=
  .leaf slice bounds.1

end Direct300.S3585
