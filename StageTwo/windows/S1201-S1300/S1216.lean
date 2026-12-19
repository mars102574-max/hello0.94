import Direct300.Schedule

namespace Direct300.S1216

def slice : Slice := ⟨4578913427, 4582498808, 14142872441, 14154517449, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 224087 := by decide +kernel

def plan : Schedule 4578913427 4582498808 14142872441 14154517449 :=
  .leaf slice bounds.1

end Direct300.S1216
