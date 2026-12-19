import Direct300.Schedule

namespace Direct300.S5755

def slice : Slice := ⟨20152574268, 20155916666, 66998103165, 67009747114, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208900 := by decide +kernel

def plan : Schedule 20152574268 20155916666 66998103165 67009747114 :=
  .leaf slice bounds.1

end Direct300.S5755
