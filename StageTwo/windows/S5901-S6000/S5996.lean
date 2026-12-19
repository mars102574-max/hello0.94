import Direct300.Schedule

namespace Direct300.S5996

def slice : Slice := ⟨20957370637, 20960707067, 69804294970, 69815938920, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208527 := by decide +kernel

def plan : Schedule 20957370637 20960707067 69804294970 69815938920 :=
  .leaf slice bounds.1

end Direct300.S5996
