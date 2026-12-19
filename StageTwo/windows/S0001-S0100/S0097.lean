import Direct300.Schedule

namespace Direct300.S0097

def slice : Slice := ⟨412530961, 416703219, 1116154180, 1128110130, 11955950⟩

theorem bounds : slice.Valid ∧ slice.pages = 260767 := by decide +kernel

def plan : Schedule 412530961 416703219 1116154180 1128110130 :=
  .leaf slice bounds.1

end Direct300.S0097
