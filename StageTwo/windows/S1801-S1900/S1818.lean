import Direct300.Schedule

namespace Direct300.S1818

def slice : Slice := ⟨6716020726, 6719540073, 21153168118, 21164813124, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 219960 := by decide +kernel

def plan : Schedule 6716020726 6719540073 21153168118 21164813124 :=
  .leaf slice bounds.1

end Direct300.S1818
