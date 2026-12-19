import Direct300.Schedule

namespace Direct300.S9184

def slice : Slice := ⟨31489546877, 31492822488, 106925205677, 106936849625, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204726 := by decide +kernel

def plan : Schedule 31489546877 31492822488 106925205677 106936849625 :=
  .leaf slice bounds.1

end Direct300.S9184
