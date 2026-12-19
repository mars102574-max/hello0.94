import Direct300.Schedule

namespace Direct300.S3067

def slice : Slice := ⟨11055420661, 11058857628, 35697784891, 35709429901, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214811 := by decide +kernel

def plan : Schedule 11055420661 11058857628 35697784891 35709429901 :=
  .leaf slice bounds.1

end Direct300.S3067
