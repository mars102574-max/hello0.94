import Direct300.Schedule

namespace Direct300.S4515

def slice : Slice := ⟨15986799239, 15990177372, 52559605902, 52571249852, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211134 := by decide +kernel

def plan : Schedule 15986799239 15990177372 52559605902 52571249852 :=
  .leaf slice bounds.1

end Direct300.S4515
