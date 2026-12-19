import Direct300.Schedule

namespace Direct300.S3679

def slice : Slice := ⟨13150077038, 13153486224, 42824530661, 42836175673, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213075 := by decide +kernel

def plan : Schedule 13150077038 13153486224 42824530661 42836175673 :=
  .leaf slice bounds.1

end Direct300.S3679
