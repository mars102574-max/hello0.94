import Direct300.Schedule

namespace Direct300.S7533

def slice : Slice := ⟨26059215306, 26062518913, 87701045206, 87712689158, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206476 := by decide +kernel

def plan : Schedule 26059215306 26062518913 87701045206 87712689158 :=
  .leaf slice bounds.1

end Direct300.S7533
