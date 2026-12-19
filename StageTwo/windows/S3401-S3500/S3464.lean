import Direct300.Schedule

namespace Direct300.S3464

def slice : Slice := ⟨12416125135, 12419543466, 40320853636, 40332498644, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213646 := by decide +kernel

def plan : Schedule 12416125135 12419543466 40320853636 40332498644 :=
  .leaf slice bounds.1

end Direct300.S3464
