import Direct300.Schedule

namespace Direct300.S5244

def slice : Slice := ⟨18441184446, 18444540449, 61048045018, 61059688967, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209751 := by decide +kernel

def plan : Schedule 18441184446 18444540449 61048045018 61059688967 :=
  .leaf slice bounds.1

end Direct300.S5244
