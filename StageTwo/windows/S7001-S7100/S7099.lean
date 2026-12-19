import Direct300.Schedule

namespace Direct300.S7099

def slice : Slice := ⟨24623626586, 24626938667, 82647571166, 82659215116, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207006 := by decide +kernel

def plan : Schedule 24623626586 24626938667 82647571166 82659215116 :=
  .leaf slice bounds.1

end Direct300.S7099
