import Direct300.Schedule

namespace Direct300.S3535

def slice : Slice := ⟨12658718219, 12662133463, 41147649305, 41159294313, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213453 := by decide +kernel

def plan : Schedule 12658718219 12662133463 41147649305 41159294313 :=
  .leaf slice bounds.1

end Direct300.S3535
