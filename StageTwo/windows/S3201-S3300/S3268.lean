import Direct300.Schedule

namespace Direct300.S3268

def slice : Slice := ⟨11745265458, 11748692682, 38038431787, 38050076796, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214202 := by decide +kernel

def plan : Schedule 11745265458 11748692682 38038431787 38050076796 :=
  .leaf slice bounds.1

end Direct300.S3268
