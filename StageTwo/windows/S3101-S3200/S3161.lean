import Direct300.Schedule

namespace Direct300.S3161

def slice : Slice := ⟨11378278593, 11381710920, 36792415777, 36804060788, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214521 := by decide +kernel

def plan : Schedule 11378278593 11381710920 36792415777 36804060788 :=
  .leaf slice bounds.1

end Direct300.S3161
