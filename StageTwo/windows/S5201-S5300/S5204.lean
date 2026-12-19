import Direct300.Schedule

namespace Direct300.S5204

def slice : Slice := ⟨18306921283, 18310278411, 60582287042, 60593930990, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209821 := by decide +kernel

def plan : Schedule 18306921283 18310278411 60582287042 60593930990 :=
  .leaf slice bounds.1

end Direct300.S5204
