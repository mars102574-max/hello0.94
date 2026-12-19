import Direct300.Schedule

namespace Direct300.S5595

def slice : Slice := ⟨19617461093, 19620807605, 65135071258, 65146715208, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209157 := by decide +kernel

def plan : Schedule 19617461093 19620807605 65135071258 65146715208 :=
  .leaf slice bounds.1

end Direct300.S5595
