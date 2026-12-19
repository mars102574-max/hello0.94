import Direct300.Schedule

namespace Direct300.S8702

def slice : Slice := ⟨29908891922, 29912175103, 101312822064, 101324466014, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205199 := by decide +kernel

def plan : Schedule 29908891922 29912175103 101312822064 101324466014 :=
  .leaf slice bounds.1

end Direct300.S8702
