import Direct300.Schedule

namespace Direct300.S5089

def slice : Slice := ⟨17920661583, 17924021999, 59243232860, 59254876809, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210026 := by decide +kernel

def plan : Schedule 17920661583 17924021999 59243232860 59254876809 :=
  .leaf slice bounds.1

end Direct300.S5089
