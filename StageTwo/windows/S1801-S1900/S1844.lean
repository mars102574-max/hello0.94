import Direct300.Schedule

namespace Direct300.S1844

def slice : Slice := ⟨6807495087, 6811012146, 21455938362, 21467583371, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219817 := by decide +kernel

def plan : Schedule 6807495087 6811012146 21455938362 21467583371 :=
  .leaf slice bounds.1

end Direct300.S1844
