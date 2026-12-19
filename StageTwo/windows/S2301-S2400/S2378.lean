import Direct300.Schedule

namespace Direct300.S2378

def slice : Slice := ⟨8674316040, 8677792611, 27674373397, 27686018406, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217286 := by decide +kernel

def plan : Schedule 8674316040 8677792611 27674373397 27686018406 :=
  .leaf slice bounds.1

end Direct300.S2378
