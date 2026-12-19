import Direct300.Schedule

namespace Direct300.S4641

def slice : Slice := ⟨16412187007, 16415561049, 54026743525, 54038387475, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210878 := by decide +kernel

def plan : Schedule 16412187007 16415561049 54026743525 54038387475 :=
  .leaf slice bounds.1

end Direct300.S4641
