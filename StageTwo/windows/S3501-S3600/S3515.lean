import Direct300.Schedule

namespace Direct300.S3515

def slice : Slice := ⟨12590404281, 12593820388, 40914749117, 40926394126, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213507 := by decide +kernel

def plan : Schedule 12590404281 12593820388 40914749117 40926394126 :=
  .leaf slice bounds.1

end Direct300.S3515
