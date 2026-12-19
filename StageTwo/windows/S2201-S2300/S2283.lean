import Direct300.Schedule

namespace Direct300.S2283

def slice : Slice := ⟨8343735492, 8347218492, 26568097499, 26579742510, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217688 := by decide +kernel

def plan : Schedule 8343735492 8347218492 26568097499 26579742510 :=
  .leaf slice bounds.1

end Direct300.S2283
