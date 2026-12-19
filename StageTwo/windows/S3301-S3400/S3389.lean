import Direct300.Schedule

namespace Direct300.S3389

def slice : Slice := ⟨12159623984, 12163045652, 39447477929, 39459122939, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213855 := by decide +kernel

def plan : Schedule 12159623984 12163045652 39447477929 39459122939 :=
  .leaf slice bounds.1

end Direct300.S3389
