import Direct300.Schedule

namespace Direct300.S3993

def slice : Slice := ⟨14218597626, 14221994448, 46481063623, 46492708631, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212302 := by decide +kernel

def plan : Schedule 14218597626 14221994448 46481063623 46492708631 :=
  .leaf slice bounds.1

end Direct300.S3993
