import Direct300.Schedule

namespace Direct300.S1376

def slice : Slice := ⟨5150903478, 5154468305, 16006073949, 16017718958, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222802 := by decide +kernel

def plan : Schedule 5150903478 5154468305 16006073949 16017718958 :=
  .leaf slice bounds.1

end Direct300.S1376
