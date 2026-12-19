import Direct300.Schedule

namespace Direct300.S4580

def slice : Slice := ⟨16206309670, 16209685677, 53316462611, 53328106561, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211001 := by decide +kernel

def plan : Schedule 16206309670 16209685677 53316462611 53328106561 :=
  .leaf slice bounds.1

end Direct300.S4580
