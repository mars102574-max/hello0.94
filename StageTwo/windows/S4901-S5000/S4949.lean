import Direct300.Schedule

namespace Direct300.S4949

def slice : Slice := ⟨17449914760, 17453279290, 57613079943, 57624723893, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210284 := by decide +kernel

def plan : Schedule 17449914760 17453279290 57613079943 57624723893 :=
  .leaf slice bounds.1

end Direct300.S4949
