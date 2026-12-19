import Direct300.Schedule

namespace Direct300.S7613

def slice : Slice := ⟨26323444315, 26326746417, 88632561161, 88644205109, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206382 := by decide +kernel

def plan : Schedule 26323444315 26326746417 88632561161 88644205109 :=
  .leaf slice bounds.1

end Direct300.S7613
