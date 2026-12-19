import Direct300.Schedule

namespace Direct300.S3727

def slice : Slice := ⟨13313671705, 13317078927, 43383491117, 43395136124, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212952 := by decide +kernel

def plan : Schedule 13313671705 13317078927 43383491117 43395136124 :=
  .leaf slice bounds.1

end Direct300.S3727
