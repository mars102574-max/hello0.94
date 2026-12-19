import Direct300.Schedule

namespace Direct300.S8302

def slice : Slice := ⟨28594300354, 28597590171, 96655242300, 96666886250, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205614 := by decide +kernel

def plan : Schedule 28594300354 28597590171 96655242300 96666886250 :=
  .leaf slice bounds.1

end Direct300.S8302
