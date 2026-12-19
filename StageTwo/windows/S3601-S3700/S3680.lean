import Direct300.Schedule

namespace Direct300.S3680

def slice : Slice := ⟨13153486224, 13156895368, 42836175673, 42847820682, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213072 := by decide +kernel

def plan : Schedule 13153486224 13156895368 42836175673 42847820682 :=
  .leaf slice bounds.1

end Direct300.S3680
