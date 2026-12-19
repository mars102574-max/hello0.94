import Direct300.Schedule

namespace Direct300.S7604

def slice : Slice := ⟨26293724550, 26297026821, 88527765615, 88539409565, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206392 := by decide +kernel

def plan : Schedule 26293724550 26297026821 88527765615 88539409565 :=
  .leaf slice bounds.1

end Direct300.S7604
