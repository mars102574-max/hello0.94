import Direct300.Schedule

namespace Direct300.S5462

def slice : Slice := ⟨19172140287, 19175490317, 63586425990, 63598069938, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209377 := by decide +kernel

def plan : Schedule 19172140287 19175490317 63586425990 63598069938 :=
  .leaf slice bounds.1

end Direct300.S5462
