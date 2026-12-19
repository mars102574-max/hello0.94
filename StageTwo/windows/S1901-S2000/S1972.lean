import Direct300.Schedule

namespace Direct300.S1972

def slice : Slice := ⟨7256986179, 7260492464, 22946499569, 22958144576, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219143 := by decide +kernel

def plan : Schedule 7256986179 7260492464 22946499569 22958144576 :=
  .leaf slice bounds.1

end Direct300.S1972
