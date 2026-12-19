import Direct300.Schedule

namespace Direct300.S6114

def slice : Slice := ⟨21350903311, 21354236913, 71178281001, 71189924952, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208351 := by decide +kernel

def plan : Schedule 21350903311 21354236913 71178281001 71189924952 :=
  .leaf slice bounds.1

end Direct300.S6114
