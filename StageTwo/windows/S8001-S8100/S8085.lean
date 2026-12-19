import Direct300.Schedule

namespace Direct300.S8085

def slice : Slice := ⟨27880003745, 27883297307, 94128505281, 94140149228, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205848 := by decide +kernel

def plan : Schedule 27880003745 27883297307 94128505281 94140149228 :=
  .leaf slice bounds.1

end Direct300.S8085
