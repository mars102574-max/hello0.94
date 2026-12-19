import Direct300.Schedule

namespace Direct300.S7955

def slice : Slice := ⟨27451690545, 27454986405, 92614791857, 92626435807, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205992 := by decide +kernel

def plan : Schedule 27451690545 27454986405 92614791857 92626435807 :=
  .leaf slice bounds.1

end Direct300.S7955
