import Direct300.Schedule

namespace Direct300.S7372

def slice : Slice := ⟨25527086083, 25530392770, 85826369352, 85838013302, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206668 := by decide +kernel

def plan : Schedule 25527086083 25530392770 85826369352 85838013302 :=
  .leaf slice bounds.1

end Direct300.S7372
