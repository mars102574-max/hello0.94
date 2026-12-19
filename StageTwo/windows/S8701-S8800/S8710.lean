import Direct300.Schedule

namespace Direct300.S8710

def slice : Slice := ⟨29935156917, 29938439969, 101405973657, 101417617607, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205191 := by decide +kernel

def plan : Schedule 29935156917 29938439969 101405973657 101417617607 :=
  .leaf slice bounds.1

end Direct300.S8710
