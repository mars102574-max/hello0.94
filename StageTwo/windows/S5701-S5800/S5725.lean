import Direct300.Schedule

namespace Direct300.S5725

def slice : Slice := ⟨20052290532, 20055633692, 66648784680, 66660428630, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208948 := by decide +kernel

def plan : Schedule 20052290532 20055633692 66648784680 66660428630 :=
  .leaf slice bounds.1

end Direct300.S5725
