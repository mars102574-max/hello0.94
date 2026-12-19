import Direct300.Schedule

namespace Direct300.S8237

def slice : Slice := ⟨28380425666, 28383716594, 95898385588, 95910029540, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205683 := by decide +kernel

def plan : Schedule 28380425666 28383716594 95898385588 95910029540 :=
  .leaf slice bounds.1

end Direct300.S8237
