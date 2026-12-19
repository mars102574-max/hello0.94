import Direct300.Schedule

namespace Direct300.S3503

def slice : Slice := ⟨12549407616, 12552824243, 40775009004, 40786654012, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213540 := by decide +kernel

def plan : Schedule 12549407616 12552824243 40775009004 40786654012 :=
  .leaf slice bounds.1

end Direct300.S3503
