import Direct300.Schedule

namespace Direct300.S7544

def slice : Slice := ⟨26095553941, 26098857340, 87829128652, 87840772602, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206463 := by decide +kernel

def plan : Schedule 26095553941 26098857340 87829128652 87840772602 :=
  .leaf slice bounds.1

end Direct300.S7544
