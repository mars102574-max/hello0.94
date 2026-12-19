import Direct300.Schedule

namespace Direct300.S0143

def slice : Slice := ⟨598496736, 602479771, 1654752717, 1666401229, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 248940 := by decide +kernel

def plan : Schedule 598496736 602479771 1654752717 1666401229 :=
  .leaf slice bounds.1

end Direct300.S0143
