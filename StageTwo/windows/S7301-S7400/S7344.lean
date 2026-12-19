import Direct300.Schedule

namespace Direct300.S7344

def slice : Slice := ⟨25434490975, 25437798205, 85500338772, 85511982721, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206702 := by decide +kernel

def plan : Schedule 25434490975 25437798205 85500338772 85511982721 :=
  .leaf slice bounds.1

end Direct300.S7344
