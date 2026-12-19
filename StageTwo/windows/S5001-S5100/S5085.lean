import Direct300.Schedule

namespace Direct300.S5085

def slice : Slice := ⟨17907219628, 17910580160, 59196657062, 59208301010, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210034 := by decide +kernel

def plan : Schedule 17907219628 17910580160 59196657062 59208301010 :=
  .leaf slice bounds.1

end Direct300.S5085
