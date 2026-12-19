import Direct300.Schedule

namespace Direct300.S9160

def slice : Slice := ⟨31410927628, 31414203606, 106645750892, 106657394842, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204749 := by decide +kernel

def plan : Schedule 31410927628 31414203606 106645750892 106657394842 :=
  .leaf slice bounds.1

end Direct300.S9160
