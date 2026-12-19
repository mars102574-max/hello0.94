import Direct300.Schedule

namespace Direct300.S4678

def slice : Slice := ⟨16537005317, 16540378181, 54457569653, 54469213603, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210804 := by decide +kernel

def plan : Schedule 16537005317 16540378181 54457569653 54469213603 :=
  .leaf slice bounds.1

end Direct300.S4678
