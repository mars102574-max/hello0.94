import Direct300.Schedule

namespace Direct300.S3465

def slice : Slice := ⟨12419543466, 12422961754, 40332498644, 40344143655, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213643 := by decide +kernel

def plan : Schedule 12419543466 12422961754 40332498644 40344143655 :=
  .leaf slice bounds.1

end Direct300.S3465
