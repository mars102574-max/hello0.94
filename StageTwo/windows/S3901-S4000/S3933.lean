import Direct300.Schedule

namespace Direct300.S3933

def slice : Slice := ⟨14014718973, 14018118074, 45782363056, 45794008065, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212444 := by decide +kernel

def plan : Schedule 14014718973 14018118074 45782363056 45794008065 :=
  .leaf slice bounds.1

end Direct300.S3933
