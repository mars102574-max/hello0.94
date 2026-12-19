import Direct300.Schedule

namespace Direct300.S2181

def slice : Slice := ⟨7988099965, 7991590200, 25380306540, 25391951549, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218140 := by decide +kernel

def plan : Schedule 7988099965 7991590200 25380306540 25391951549 :=
  .leaf slice bounds.1

end Direct300.S2181
