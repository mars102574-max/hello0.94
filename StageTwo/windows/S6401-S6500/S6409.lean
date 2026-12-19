import Direct300.Schedule

namespace Direct300.S6409

def slice : Slice := ⟨22333304907, 22336631690, 74613246076, 74624890024, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207924 := by decide +kernel

def plan : Schedule 22333304907 22336631690 74613246076 74624890024 :=
  .leaf slice bounds.1

end Direct300.S6409
