import Direct300.Schedule

namespace Direct300.S2309

def slice : Slice := ⟨8434271086, 8437752297, 26870867747, 26882512754, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217576 := by decide +kernel

def plan : Schedule 8434271086 8437752297 26870867747 26882512754 :=
  .leaf slice bounds.1

end Direct300.S2309
