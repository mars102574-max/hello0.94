import Direct300.Schedule

namespace Direct300.S5551

def slice : Slice := ⟨19470188639, 19473536305, 64622737484, 64634381434, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209230 := by decide +kernel

def plan : Schedule 19470188639 19473536305 64622737484 64634381434 :=
  .leaf slice bounds.1

end Direct300.S5551
