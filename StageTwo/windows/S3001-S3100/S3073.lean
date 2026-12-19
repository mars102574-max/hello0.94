import Direct300.Schedule

namespace Direct300.S3073

def slice : Slice := ⟨11076041711, 11079478377, 35767654948, 35779299958, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214792 := by decide +kernel

def plan : Schedule 11076041711 11079478377 35767654948 35779299958 :=
  .leaf slice bounds.1

end Direct300.S3073
