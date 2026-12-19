import Direct300.Schedule

namespace Direct300.S3351

def slice : Slice := ⟨12029567102, 12032990491, 39004967572, 39016612579, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213962 := by decide +kernel

def plan : Schedule 12029567102 12032990491 39004967572 39016612579 :=
  .leaf slice bounds.1

end Direct300.S3351
