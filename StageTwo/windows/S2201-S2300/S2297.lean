import Direct300.Schedule

namespace Direct300.S2297

def slice : Slice := ⟨8392491204, 8395973239, 26731127631, 26742772643, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217628 := by decide +kernel

def plan : Schedule 8392491204 8395973239 26731127631 26742772643 :=
  .leaf slice bounds.1

end Direct300.S2297
