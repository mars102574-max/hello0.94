import Direct300.Schedule

namespace Direct300.S3072

def slice : Slice := ⟨11072604995, 11076041711, 35756009940, 35767654948, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214795 := by decide +kernel

def plan : Schedule 11072604995 11076041711 35756009940 35767654948 :=
  .leaf slice bounds.1

end Direct300.S3072
