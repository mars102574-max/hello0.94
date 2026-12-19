import Direct300.Schedule

namespace Direct300.S2336

def slice : Slice := ⟨8528239908, 8531719286, 27185283000, 27196928009, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217462 := by decide +kernel

def plan : Schedule 8528239908 8531719286 27185283000 27196928009 :=
  .leaf slice bounds.1

end Direct300.S2336
