import Direct300.Schedule

namespace Direct300.S6750

def slice : Slice := ⟨23466456169, 23469775482, 78583832824, 78595476772, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207458 := by decide +kernel

def plan : Schedule 23466456169 23469775482 78583832824 78595476772 :=
  .leaf slice bounds.1

end Direct300.S6750
