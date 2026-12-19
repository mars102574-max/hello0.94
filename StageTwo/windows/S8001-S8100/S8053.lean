import Direct300.Schedule

namespace Direct300.S8053

def slice : Slice := ⟨27774600468, 27777894593, 93755898897, 93767542848, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205883 := by decide +kernel

def plan : Schedule 27774600468 27777894593 93755898897 93767542848 :=
  .leaf slice bounds.1

end Direct300.S8053
