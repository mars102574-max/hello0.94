import Direct300.Schedule

namespace Direct300.S8047

def slice : Slice := ⟨27754835351, 27758129581, 93686035202, 93697679150, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205890 := by decide +kernel

def plan : Schedule 27754835351 27758129581 93686035202 93697679150 :=
  .leaf slice bounds.1

end Direct300.S8047
