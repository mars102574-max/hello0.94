import Direct300.Schedule

namespace Direct300.S7756

def slice : Slice := ⟨26795456443, 26798755899, 90297645925, 90309289874, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206216 := by decide +kernel

def plan : Schedule 26795456443 26798755899 90297645925 90309289874 :=
  .leaf slice bounds.1

end Direct300.S7756
