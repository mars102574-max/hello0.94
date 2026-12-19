import Direct300.Schedule

namespace Direct300.S7395

def slice : Slice := ⟨25603134994, 25606441236, 86094180191, 86105824138, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206641 := by decide +kernel

def plan : Schedule 25603134994 25606441236 86094180191 86105824138 :=
  .leaf slice bounds.1

end Direct300.S7395
