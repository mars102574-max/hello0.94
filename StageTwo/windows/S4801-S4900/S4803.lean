import Direct300.Schedule

namespace Direct300.S4803

def slice : Slice := ⟨16958369836, 16961738792, 55913063331, 55924707281, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210560 := by decide +kernel

def plan : Schedule 16958369836 16961738792 55913063331 55924707281 :=
  .leaf slice bounds.1

end Direct300.S4803
