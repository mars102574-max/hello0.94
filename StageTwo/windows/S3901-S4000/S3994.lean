import Direct300.Schedule

namespace Direct300.S3994

def slice : Slice := ⟨14221994448, 14225391233, 46492708631, 46504353642, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212300 := by decide +kernel

def plan : Schedule 14221994448 14225391233 46492708631 46504353642 :=
  .leaf slice bounds.1

end Direct300.S3994
