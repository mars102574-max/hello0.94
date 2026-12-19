import Direct300.Schedule

namespace Direct300.S4841

def slice : Slice := ⟨17086368565, 17089736355, 56355533407, 56367177356, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210487 := by decide +kernel

def plan : Schedule 17086368565 17089736355 56355533407 56367177356 :=
  .leaf slice bounds.1

end Direct300.S4841
