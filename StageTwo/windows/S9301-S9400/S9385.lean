import Direct300.Schedule

namespace Direct300.S9385

def slice : Slice := ⟨32147640495, 32150913076, 109265639507, 109277283457, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204537 := by decide +kernel

def plan : Schedule 32147640495 32150913076 109265639507 109277283457 :=
  .leaf slice bounds.1

end Direct300.S9385
