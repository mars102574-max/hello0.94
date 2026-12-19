import Direct300.Schedule

namespace Direct300.S3586

def slice : Slice := ⟨12832841138, 12836254207, 41741544784, 41753189796, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213317 := by decide +kernel

def plan : Schedule 12832841138 12836254207 41741544784 41753189796 :=
  .leaf slice bounds.1

end Direct300.S3586
