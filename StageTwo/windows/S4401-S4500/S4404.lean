import Direct300.Schedule

namespace Direct300.S4404

def slice : Slice := ⟨15611619789, 15615001630, 51267127517, 51278771468, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211366 := by decide +kernel

def plan : Schedule 15611619789 15615001630 51267127517 51278771468 :=
  .leaf slice bounds.1

end Direct300.S4404
