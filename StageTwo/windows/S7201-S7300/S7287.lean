import Direct300.Schedule

namespace Direct300.S7287

def slice : Slice := ⟨25245946628, 25249254971, 84836633653, 84848277603, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206772 := by decide +kernel

def plan : Schedule 25245946628 25249254971 84836633653 84848277603 :=
  .leaf slice bounds.1

end Direct300.S7287
