import Direct300.Schedule

namespace Direct300.S2410

def slice : Slice := ⟨8785533627, 8789008094, 28047013699, 28058658706, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217155 := by decide +kernel

def plan : Schedule 8785533627 8789008094 28047013699 28058658706 :=
  .leaf slice bounds.1

end Direct300.S2410
