import Direct300.Schedule

namespace Direct300.S0181

def slice : Slice := ⟨748927201, 752862368, 2097396233, 2109044746, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 245948 := by decide +kernel

def plan : Schedule 748927201 752862368 2097396233 2109044746 :=
  .leaf slice bounds.1

end Direct300.S0181
