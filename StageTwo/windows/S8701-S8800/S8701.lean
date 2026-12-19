import Direct300.Schedule

namespace Direct300.S8701

def slice : Slice := ⟨29905608724, 29908891922, 101301178113, 101312822064, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205200 := by decide +kernel

def plan : Schedule 29905608724 29908891922 101301178113 101312822064 :=
  .leaf slice bounds.1

end Direct300.S8701
