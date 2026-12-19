import Direct300.Schedule

namespace Direct300.S6291

def slice : Slice := ⟨21940585230, 21943914699, 73239260046, 73250903996, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208092 := by decide +kernel

def plan : Schedule 21940585230 21943914699 73239260046 73250903996 :=
  .leaf slice bounds.1

end Direct300.S6291
