import Direct300.Schedule

namespace Direct300.S7903

def slice : Slice := ⟨27280281207, 27283577997, 92009306487, 92020950437, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206050 := by decide +kernel

def plan : Schedule 27280281207 27283577997 92009306487 92020950437 :=
  .leaf slice bounds.1

end Direct300.S7903
