import Direct300.Schedule

namespace Direct300.S7035

def slice : Slice := ⟨24411611326, 24414924704, 81902358404, 81914002354, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207087 := by decide +kernel

def plan : Schedule 24411611326 24414924704 81902358404 81914002354 :=
  .leaf slice bounds.1

end Direct300.S7035
