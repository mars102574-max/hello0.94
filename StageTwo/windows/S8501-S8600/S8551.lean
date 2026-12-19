import Direct300.Schedule

namespace Direct300.S8551

def slice : Slice := ⟨29412944806, 29416230452, 99554585703, 99566229650, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205353 := by decide +kernel

def plan : Schedule 29412944806 29416230452 99554585703 99566229650 :=
  .leaf slice bounds.1

end Direct300.S8551
