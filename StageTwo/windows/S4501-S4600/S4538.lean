import Direct300.Schedule

namespace Direct300.S4538

def slice : Slice := ⟨16064487969, 16067865346, 52827416737, 52839060687, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211087 := by decide +kernel

def plan : Schedule 16064487969 16067865346 52827416737 52839060687 :=
  .leaf slice bounds.1

end Direct300.S4538
