import Direct300.Schedule

namespace Direct300.S3482

def slice : Slice := ⟨12477648387, 12481065929, 40530463805, 40542108814, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213597 := by decide +kernel

def plan : Schedule 12477648387 12481065929 40530463805 40542108814 :=
  .leaf slice bounds.1

end Direct300.S3482
