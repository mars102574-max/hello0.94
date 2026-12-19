import Direct300.Schedule

namespace Direct300.S3740

def slice : Slice := ⟨13357962438, 13361369134, 43534876239, 43546521248, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212919 := by decide +kernel

def plan : Schedule 13357962438 13361369134 43534876239 43546521248 :=
  .leaf slice bounds.1

end Direct300.S3740
