import Direct300.Schedule

namespace Direct300.S5317

def slice : Slice := ⟨18686099427, 18689453400, 61898053326, 61909697274, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209624 := by decide +kernel

def plan : Schedule 18686099427 18689453400 61898053326 61909697274 :=
  .leaf slice bounds.1

end Direct300.S5317
