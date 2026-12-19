import Direct300.Schedule

namespace Direct300.S5623

def slice : Slice := ⟨19711153578, 19714499361, 65461101842, 65472745792, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209112 := by decide +kernel

def plan : Schedule 19711153578 19714499361 65461101842 65472745792 :=
  .leaf slice bounds.1

end Direct300.S5623
