import Direct300.Schedule

namespace Direct300.S9183

def slice : Slice := ⟨31486271251, 31489546877, 106913561728, 106925205677, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204727 := by decide +kernel

def plan : Schedule 31486271251 31489546877 106913561728 106925205677 :=
  .leaf slice bounds.1

end Direct300.S9183
