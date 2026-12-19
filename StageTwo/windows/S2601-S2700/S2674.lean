import Direct300.Schedule

namespace Direct300.S2674

def slice : Slice := ⟨9700613435, 9704071635, 31121296188, 31132941197, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216138 := by decide +kernel

def plan : Schedule 9700613435 9704071635 31121296188 31132941197 :=
  .leaf slice bounds.1

end Direct300.S2674
