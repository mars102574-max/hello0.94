import Direct300.Schedule

namespace Direct300.S6115

def slice : Slice := ⟨21354236913, 21357570490, 71189924952, 71201568898, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208349 := by decide +kernel

def plan : Schedule 21354236913 21357570490 71189924952 71201568898 :=
  .leaf slice bounds.1

end Direct300.S6115
