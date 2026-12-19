import Direct300.Schedule

namespace Direct300.S8247

def slice : Slice := ⟨28413334169, 28416624925, 96014825081, 96026469031, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205673 := by decide +kernel

def plan : Schedule 28413334169 28416624925 96014825081 96026469031 :=
  .leaf slice bounds.1

end Direct300.S8247
