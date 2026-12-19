import Direct300.Schedule

namespace Direct300.S3542

def slice : Slice := ⟨12682624028, 12686038971, 41229164372, 41240809379, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213434 := by decide +kernel

def plan : Schedule 12682624028 12686038971 41229164372 41240809379 :=
  .leaf slice bounds.1

end Direct300.S3542
