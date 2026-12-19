import Direct300.Schedule

namespace Direct300.S2286

def slice : Slice := ⟨8354184284, 8357667076, 26603032529, 26614677538, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217675 := by decide +kernel

def plan : Schedule 8354184284 8357667076 26603032529 26614677538 :=
  .leaf slice bounds.1

end Direct300.S2286
