import Direct300.Schedule

namespace Direct300.S3019

def slice : Slice := ⟨10890386887, 10893826284, 35138824438, 35150469450, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214963 := by decide +kernel

def plan : Schedule 10890386887 10893826284 35138824438 35150469450 :=
  .leaf slice bounds.1

end Direct300.S3019
