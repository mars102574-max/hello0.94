import Direct300.Schedule

namespace Direct300.S5702

def slice : Slice := ⟨19975390818, 19978734565, 66380973846, 66392617796, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208985 := by decide +kernel

def plan : Schedule 19975390818 19978734565 66380973846 66392617796 :=
  .leaf slice bounds.1

end Direct300.S5702
