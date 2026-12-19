import Direct300.Schedule

namespace Direct300.S2198

def slice : Slice := ⟨8047424096, 8050913100, 25578271698, 25589916708, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218063 := by decide +kernel

def plan : Schedule 8047424096 8050913100 25578271698 25589916708 :=
  .leaf slice bounds.1

end Direct300.S2198
