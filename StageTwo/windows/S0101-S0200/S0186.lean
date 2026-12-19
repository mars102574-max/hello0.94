import Direct300.Schedule

namespace Direct300.S0186

def slice : Slice := ⟨768592047, 772521753, 2155638799, 2167287313, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 245607 := by decide +kernel

def plan : Schedule 768592047 772521753 2155638799 2167287313 :=
  .leaf slice bounds.1

end Direct300.S0186
