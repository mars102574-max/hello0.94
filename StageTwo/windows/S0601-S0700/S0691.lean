import Direct300.Schedule

namespace Direct300.S0691

def slice : Slice := ⟨2675752433, 2679430575, 8035801515, 8047433483, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229884 := by decide +kernel

def plan : Schedule 2675752433 2679430575 8035801515 8047433483 :=
  .leaf slice bounds.1

end Direct300.S0691
