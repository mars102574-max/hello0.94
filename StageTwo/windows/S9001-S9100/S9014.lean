import Direct300.Schedule

namespace Direct300.S9014

def slice : Slice := ⟨30932469744, 30935747975, 104945734277, 104957378227, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204890 := by decide +kernel

def plan : Schedule 30932469744 30935747975 104945734277 104957378227 :=
  .leaf slice bounds.1

end Direct300.S9014
