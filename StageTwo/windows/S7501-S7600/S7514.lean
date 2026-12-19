import Direct300.Schedule

namespace Direct300.S7514

def slice : Slice := ⟨25996443182, 25999747149, 87479810168, 87491454119, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206498 := by decide +kernel

def plan : Schedule 25996443182 25999747149 87479810168 87491454119 :=
  .leaf slice bounds.1

end Direct300.S7514
