import Direct300.Schedule

namespace Direct300.S2502

def slice : Slice := ⟨9104915280, 9108383868, 29118354564, 29129999575, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216787 := by decide +kernel

def plan : Schedule 9104915280 9108383868 29118354564 29129999575 :=
  .leaf slice bounds.1

end Direct300.S2502
