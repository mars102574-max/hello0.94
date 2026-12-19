import Direct300.Schedule

namespace Direct300.S5000

def slice : Slice := ⟨17621467879, 17624830896, 58206921362, 58218565312, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210189 := by decide +kernel

def plan : Schedule 17621467879 17624830896 58206921362 58218565312 :=
  .leaf slice bounds.1

end Direct300.S5000
