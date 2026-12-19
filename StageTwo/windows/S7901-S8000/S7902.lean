import Direct300.Schedule

namespace Direct300.S7902

def slice : Slice := ⟨27276984399, 27280281207, 91997662539, 92009306487, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206051 := by decide +kernel

def plan : Schedule 27276984399 27280281207 91997662539 92009306487 :=
  .leaf slice bounds.1

end Direct300.S7902
