import Direct300.Schedule

namespace Direct300.S4625

def slice : Slice := ⟨16358197980, 16361572535, 53840440335, 53852084286, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210910 := by decide +kernel

def plan : Schedule 16358197980 16361572535 53840440335 53852084286 :=
  .leaf slice bounds.1

end Direct300.S4625
