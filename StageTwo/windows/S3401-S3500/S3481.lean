import Direct300.Schedule

namespace Direct300.S3481

def slice : Slice := ⟨12474230801, 12477648387, 40518818797, 40530463805, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213600 := by decide +kernel

def plan : Schedule 12474230801 12477648387 40518818797 40530463805 :=
  .leaf slice bounds.1

end Direct300.S3481
