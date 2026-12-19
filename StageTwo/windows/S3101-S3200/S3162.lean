import Direct300.Schedule

namespace Direct300.S3162

def slice : Slice := ⟨11381710920, 11385143198, 36804060788, 36815705796, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214518 := by decide +kernel

def plan : Schedule 11381710920 11385143198 36804060788 36815705796 :=
  .leaf slice bounds.1

end Direct300.S3162
