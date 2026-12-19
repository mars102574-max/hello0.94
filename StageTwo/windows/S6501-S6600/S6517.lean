import Direct300.Schedule

namespace Direct300.S6517

def slice : Slice := ⟨22692468075, 22695792447, 75870792612, 75882436563, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207774 := by decide +kernel

def plan : Schedule 22692468075 22695792447 75870792612 75882436563 :=
  .leaf slice bounds.1

end Direct300.S6517
