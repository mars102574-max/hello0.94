import Direct300.Schedule

namespace Direct300.S4376

def slice : Slice := ⟨15516914472, 15520297264, 50941096934, 50952740884, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211425 := by decide +kernel

def plan : Schedule 15516914472 15520297264 50941096934 50952740884 :=
  .leaf slice bounds.1

end Direct300.S4376
