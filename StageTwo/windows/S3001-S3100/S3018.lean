import Direct300.Schedule

namespace Direct300.S3018

def slice : Slice := ⟨10886947440, 10890386887, 35127179432, 35138824438, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214966 := by decide +kernel

def plan : Schedule 10886947440 10890386887 35127179432 35138824438 :=
  .leaf slice bounds.1

end Direct300.S3018
