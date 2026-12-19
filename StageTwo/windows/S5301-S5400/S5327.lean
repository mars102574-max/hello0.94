import Direct300.Schedule

namespace Direct300.S5327

def slice : Slice := ⟨18719637921, 18722991619, 62014492818, 62026136767, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209607 := by decide +kernel

def plan : Schedule 18719637921 18722991619 62014492818 62026136767 :=
  .leaf slice bounds.1

end Direct300.S5327
