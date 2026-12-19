import Direct300.Schedule

namespace Direct300.S7678

def slice : Slice := ⟨26538042214, 26541343107, 89389417871, 89401061821, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206306 := by decide +kernel

def plan : Schedule 26538042214 26541343107 89389417871 89401061821 :=
  .leaf slice bounds.1

end Direct300.S7678
