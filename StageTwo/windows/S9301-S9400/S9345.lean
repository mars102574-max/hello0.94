import Direct300.Schedule

namespace Direct300.S9345

def slice : Slice := ⟨32016725026, 32019998204, 108799881533, 108811525480, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204574 := by decide +kernel

def plan : Schedule 32016725026 32019998204 108799881533 108811525480 :=
  .leaf slice bounds.1

end Direct300.S9345
