import Direct300.Schedule

namespace Direct300.S3936

def slice : Slice := ⟨14024916162, 14028315148, 45817298086, 45828943095, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212437 := by decide +kernel

def plan : Schedule 14024916162 14028315148 45817298086 45828943095 :=
  .leaf slice bounds.1

end Direct300.S3936
