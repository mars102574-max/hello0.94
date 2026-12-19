import Direct300.Schedule

namespace Direct300.S2287

def slice : Slice := ⟨8357667076, 8361149799, 26614677538, 26626322547, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217671 := by decide +kernel

def plan : Schedule 8357667076 8361149799 26614677538 26626322547 :=
  .leaf slice bounds.1

end Direct300.S2287
