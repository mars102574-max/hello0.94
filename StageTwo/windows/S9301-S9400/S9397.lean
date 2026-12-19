import Direct300.Schedule

namespace Direct300.S9397

def slice : Slice := ⟨32186910481, 32190182884, 109405366899, 109417010851, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204526 := by decide +kernel

def plan : Schedule 32186910481 32190182884 109405366899 109417010851 :=
  .leaf slice bounds.1

end Direct300.S9397
