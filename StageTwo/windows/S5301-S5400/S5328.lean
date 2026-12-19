import Direct300.Schedule

namespace Direct300.S5328

def slice : Slice := ⟨18722991619, 18726345289, 62026136767, 62037780716, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209605 := by decide +kernel

def plan : Schedule 18722991619 18726345289 62026136767 62037780716 :=
  .leaf slice bounds.1

end Direct300.S5328
