import Direct300.Schedule

namespace Direct300.S6696

def slice : Slice := ⟨23287181520, 23290501988, 77955059555, 77966703503, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207530 := by decide +kernel

def plan : Schedule 23287181520 23290501988 77955059555 77966703503 :=
  .leaf slice bounds.1

end Direct300.S6696
