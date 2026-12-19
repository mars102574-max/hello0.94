import Direct300.Schedule

namespace Direct300.S7194

def slice : Slice := ⟨24938184651, 24941494830, 83753746360, 83765390309, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206887 := by decide +kernel

def plan : Schedule 24938184651 24941494830 83753746360 83765390309 :=
  .leaf slice bounds.1

end Direct300.S7194
