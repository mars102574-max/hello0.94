import Direct300.Schedule

namespace Direct300.S3804

def slice : Slice := ⟨13575909937, 13579314068, 44280156841, 44291801850, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212759 := by decide +kernel

def plan : Schedule 13575909937 13579314068 44280156841 44291801850 :=
  .leaf slice bounds.1

end Direct300.S3804
