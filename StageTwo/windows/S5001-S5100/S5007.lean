import Direct300.Schedule

namespace Direct300.S5007

def slice : Slice := ⟨17645008377, 17648371188, 58288429007, 58300072959, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210176 := by decide +kernel

def plan : Schedule 17645008377 17648371188 58288429007 58300072959 :=
  .leaf slice bounds.1

end Direct300.S5007
