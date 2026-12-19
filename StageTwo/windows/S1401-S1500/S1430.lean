import Direct300.Schedule

namespace Direct300.S1430

def slice : Slice := ⟨5343234595, 5346793069, 16634904457, 16646549466, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222405 := by decide +kernel

def plan : Schedule 5343234595 5346793069 16634904457 16646549466 :=
  .leaf slice bounds.1

end Direct300.S1430
