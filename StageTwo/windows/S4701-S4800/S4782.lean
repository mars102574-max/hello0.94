import Direct300.Schedule

namespace Direct300.S4782

def slice : Slice := ⟨16887614627, 16890984232, 55668540391, 55680184341, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210601 := by decide +kernel

def plan : Schedule 16887614627 16890984232 55668540391 55680184341 :=
  .leaf slice bounds.1

end Direct300.S4782
