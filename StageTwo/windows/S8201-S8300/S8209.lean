import Direct300.Schedule

namespace Direct300.S8209

def slice : Slice := ⟨28288272718, 28291564127, 95572355006, 95583998956, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205714 := by decide +kernel

def plan : Schedule 28288272718 28291564127 95572355006 95583998956 :=
  .leaf slice bounds.1

end Direct300.S8209
