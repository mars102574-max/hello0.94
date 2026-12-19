import Direct300.Schedule

namespace Direct300.S3951

def slice : Slice := ⟨14075896943, 14079295357, 45991973226, 46003618238, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212401 := by decide +kernel

def plan : Schedule 14075896943 14079295357 45991973226 46003618238 :=
  .leaf slice bounds.1

end Direct300.S3951
