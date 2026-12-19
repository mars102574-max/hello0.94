import Direct300.Schedule

namespace Direct300.S8086

def slice : Slice := ⟨27883297307, 27886590853, 94140149228, 94151793179, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205847 := by decide +kernel

def plan : Schedule 27883297307 27886590853 94140149228 94151793179 :=
  .leaf slice bounds.1

end Direct300.S8086
