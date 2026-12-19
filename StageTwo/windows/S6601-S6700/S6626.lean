import Direct300.Schedule

namespace Direct300.S6626

def slice : Slice := ⟨23054695114, 23058017096, 77139983096, 77151627047, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207624 := by decide +kernel

def plan : Schedule 23054695114 23058017096 77139983096 77151627047 :=
  .leaf slice bounds.1

end Direct300.S6626
