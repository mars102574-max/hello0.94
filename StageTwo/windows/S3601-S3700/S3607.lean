import Direct300.Schedule

namespace Direct300.S3607

def slice : Slice := ⟨12904506700, 12907918882, 41986089983, 41997734992, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213262 := by decide +kernel

def plan : Schedule 12904506700 12907918882 41986089983 41997734992 :=
  .leaf slice bounds.1

end Direct300.S3607
