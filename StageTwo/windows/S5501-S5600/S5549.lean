import Direct300.Schedule

namespace Direct300.S5549

def slice : Slice := ⟨19463493229, 19466840947, 64599449587, 64611093535, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209233 := by decide +kernel

def plan : Schedule 19463493229 19466840947 64599449587 64611093535 :=
  .leaf slice bounds.1

end Direct300.S5549
