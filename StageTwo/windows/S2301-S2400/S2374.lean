import Direct300.Schedule

namespace Direct300.S2374

def slice : Slice := ⟨8660409095, 8663885930, 27627793359, 27639438366, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217303 := by decide +kernel

def plan : Schedule 8660409095 8663885930 27627793359 27639438366 :=
  .leaf slice bounds.1

end Direct300.S2374
