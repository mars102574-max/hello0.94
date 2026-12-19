import Direct300.Schedule

namespace Direct300.S8303

def slice : Slice := ⟨28597590171, 28600879970, 96666886250, 96678530197, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205613 := by decide +kernel

def plan : Schedule 28597590171 28600879970 96666886250 96678530197 :=
  .leaf slice bounds.1

end Direct300.S8303
