import Direct300.Schedule

namespace Direct300.S3811

def slice : Slice := ⟨13599738022, 13603141875, 44361671908, 44373316916, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212741 := by decide +kernel

def plan : Schedule 13599738022 13603141875 44361671908 44373316916 :=
  .leaf slice bounds.1

end Direct300.S3811
