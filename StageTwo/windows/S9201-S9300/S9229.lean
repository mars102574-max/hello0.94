import Direct300.Schedule

namespace Direct300.S9229

def slice : Slice := ⟨31636934305, 31640209231, 107449183401, 107460827347, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204683 := by decide +kernel

def plan : Schedule 31636934305 31640209231 107449183401 107460827347 :=
  .leaf slice bounds.1

end Direct300.S9229
