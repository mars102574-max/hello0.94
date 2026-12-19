import Direct300.Schedule

namespace Direct300.S4198

def slice : Slice := ⟨14914172755, 14917562063, 48868290557, 48879935567, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211832 := by decide +kernel

def plan : Schedule 14914172755 14917562063 48868290557 48879935567 :=
  .leaf slice bounds.1

end Direct300.S4198
