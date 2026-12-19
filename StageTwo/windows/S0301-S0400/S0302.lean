import Direct300.Schedule

namespace Direct300.S0302

def slice : Slice := ⟨1218925482, 1222764302, 3508135665, 3519795932, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 239927 := by decide +kernel

def plan : Schedule 1218925482 1222764302 3508135665 3519795932 :=
  .leaf slice bounds.1

end Direct300.S0302
