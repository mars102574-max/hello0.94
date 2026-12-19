import Direct300.Schedule

namespace Direct300.S3529

def slice : Slice := ⟨12638225849, 12641641351, 41077779249, 41089424256, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213469 := by decide +kernel

def plan : Schedule 12638225849 12641641351 41077779249 41089424256 :=
  .leaf slice bounds.1

end Direct300.S3529
