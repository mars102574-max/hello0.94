import Direct300.Schedule

namespace Direct300.S3432

def slice : Slice := ⟨12306715237, 12310134983, 39948213332, 39959858344, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213735 := by decide +kernel

def plan : Schedule 12306715237 12310134983 39948213332 39959858344 :=
  .leaf slice bounds.1

end Direct300.S3432
