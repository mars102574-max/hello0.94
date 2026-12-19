import Direct300.Schedule

namespace Direct300.S6150

def slice : Slice := ⟨21470898062, 21474230813, 71597463180, 71609107131, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208297 := by decide +kernel

def plan : Schedule 21470898062 21474230813 71597463180 71609107131 :=
  .leaf slice bounds.1

end Direct300.S6150
