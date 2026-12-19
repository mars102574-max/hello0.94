import Direct300.Schedule

namespace Direct300.S8699

def slice : Slice := ⟨29899042281, 29902325511, 101277890214, 101289534165, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205202 := by decide +kernel

def plan : Schedule 29899042281 29902325511 101277890214 101289534165 :=
  .leaf slice bounds.1

end Direct300.S8699
