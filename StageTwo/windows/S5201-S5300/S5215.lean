import Direct300.Schedule

namespace Direct300.S5215

def slice : Slice := ⟨18343848143, 18347204961, 60710370486, 60722014436, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209802 := by decide +kernel

def plan : Schedule 18343848143 18347204961 60710370486 60722014436 :=
  .leaf slice bounds.1

end Direct300.S5215
