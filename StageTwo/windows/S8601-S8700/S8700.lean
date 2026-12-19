import Direct300.Schedule

namespace Direct300.S8700

def slice : Slice := ⟨29902325511, 29905608724, 101289534165, 101301178113, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205201 := by decide +kernel

def plan : Schedule 29902325511 29905608724 101289534165 101301178113 :=
  .leaf slice bounds.1

end Direct300.S8700
