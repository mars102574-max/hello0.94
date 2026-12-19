import Direct300.Schedule

namespace Direct300.S8805

def slice : Slice := ⟨30246974976, 30250256501, 102512148853, 102523792800, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205096 := by decide +kernel

def plan : Schedule 30246974976 30250256501 102512148853 102523792800 :=
  .leaf slice bounds.1

end Direct300.S8805
