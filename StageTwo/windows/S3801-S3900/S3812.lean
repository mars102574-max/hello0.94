import Direct300.Schedule

namespace Direct300.S3812

def slice : Slice := ⟨13603141875, 13606545689, 44373316916, 44384961925, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212739 := by decide +kernel

def plan : Schedule 13603141875 13606545689 44373316916 44384961925 :=
  .leaf slice bounds.1

end Direct300.S3812
