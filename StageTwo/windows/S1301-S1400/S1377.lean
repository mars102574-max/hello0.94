import Direct300.Schedule

namespace Direct300.S1377

def slice : Slice := ⟨5154468305, 5158033013, 16017718958, 16029363969, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222795 := by decide +kernel

def plan : Schedule 5154468305 5158033013 16017718958 16029363969 :=
  .leaf slice bounds.1

end Direct300.S1377
