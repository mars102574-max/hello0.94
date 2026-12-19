import Direct300.Schedule

namespace Direct300.S3141

def slice : Slice := ⟨11309621837, 11313055138, 36559515590, 36571160598, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214582 := by decide +kernel

def plan : Schedule 11309621837 11313055138 36559515590 36571160598 :=
  .leaf slice bounds.1

end Direct300.S3141
