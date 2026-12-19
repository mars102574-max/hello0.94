import Direct300.Schedule

namespace Direct300.S3612

def slice : Slice := ⟨12921567190, 12924979162, 42044315032, 42055960041, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213249 := by decide +kernel

def plan : Schedule 12921567190 12924979162 42044315032 42055960041 :=
  .leaf slice bounds.1

end Direct300.S3612
