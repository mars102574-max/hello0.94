import Direct300.Schedule

namespace Direct300.S7283

def slice : Slice := ⟨25232713061, 25236021482, 84790057858, 84801701805, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206777 := by decide +kernel

def plan : Schedule 25232713061 25236021482 84790057858 84801701805 :=
  .leaf slice bounds.1

end Direct300.S7283
