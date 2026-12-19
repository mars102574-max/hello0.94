import Direct300.Schedule

namespace Direct300.S3775

def slice : Slice := ⟨13477172811, 13480578099, 43942451567, 43954096578, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212831 := by decide +kernel

def plan : Schedule 13477172811 13480578099 43942451567 43954096578 :=
  .leaf slice bounds.1

end Direct300.S3775
