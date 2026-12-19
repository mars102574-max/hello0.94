import Direct300.Schedule

namespace Direct300.S2151

def slice : Slice := ⟨7883358922, 7886851355, 25030956257, 25042601266, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218278 := by decide +kernel

def plan : Schedule 7883358922 7886851355 25030956257 25042601266 :=
  .leaf slice bounds.1

end Direct300.S2151
