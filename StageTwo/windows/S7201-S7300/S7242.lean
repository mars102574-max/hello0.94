import Direct300.Schedule

namespace Direct300.S7242

def slice : Slice := ⟨25097050862, 25100360090, 84312655931, 84324299880, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206827 := by decide +kernel

def plan : Schedule 25097050862 25100360090 84312655931 84324299880 :=
  .leaf slice bounds.1

end Direct300.S7242
