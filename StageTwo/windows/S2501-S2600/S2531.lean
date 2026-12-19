import Direct300.Schedule

namespace Direct300.S2531

def slice : Slice := ⟨9205478997, 9208945780, 29456059837, 29467704848, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216674 := by decide +kernel

def plan : Schedule 9205478997 9208945780 29456059837 29467704848 :=
  .leaf slice bounds.1

end Direct300.S2531
