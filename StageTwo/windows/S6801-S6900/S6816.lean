import Direct300.Schedule

namespace Direct300.S6816

def slice : Slice := ⟨23685485325, 23688803240, 79352333483, 79363977432, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207370 := by decide +kernel

def plan : Schedule 23685485325 23688803240 79352333483 79363977432 :=
  .leaf slice bounds.1

end Direct300.S6816
