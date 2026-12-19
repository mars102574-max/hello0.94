import Direct300.Schedule

namespace Direct300.S3606

def slice : Slice := ⟨12901094476, 12904506700, 41974444974, 41986089983, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213264 := by decide +kernel

def plan : Schedule 12901094476 12904506700 41974444974 41986089983 :=
  .leaf slice bounds.1

end Direct300.S3606
