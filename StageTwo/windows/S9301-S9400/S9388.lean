import Direct300.Schedule

namespace Direct300.S9388

def slice : Slice := ⟨32157458193, 32160730729, 109300571356, 109312215306, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204534 := by decide +kernel

def plan : Schedule 32157458193 32160730729 109300571356 109312215306 :=
  .leaf slice bounds.1

end Direct300.S9388
