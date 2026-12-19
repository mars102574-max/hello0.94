import Direct300.Schedule

namespace Direct300.S8210

def slice : Slice := ⟨28291564127, 28294855519, 95583998956, 95595642906, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205712 := by decide +kernel

def plan : Schedule 28291564127 28294855519 95583998956 95595642906 :=
  .leaf slice bounds.1

end Direct300.S8210
