import Direct300.Schedule

namespace Direct300.S2409

def slice : Slice := ⟨8782059093, 8785533627, 28035368686, 28047013699, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 217159 := by decide +kernel

def plan : Schedule 8782059093 8785533627 28035368686 28047013699 :=
  .leaf slice bounds.1

end Direct300.S2409
