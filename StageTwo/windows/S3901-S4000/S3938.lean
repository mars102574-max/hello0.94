import Direct300.Schedule

namespace Direct300.S3938

def slice : Slice := ⟨14031714096, 14035113006, 45840588104, 45852233115, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212432 := by decide +kernel

def plan : Schedule 14031714096 14035113006 45840588104 45852233115 :=
  .leaf slice bounds.1

end Direct300.S3938
