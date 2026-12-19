import Direct300.Schedule

namespace Direct300.S9114

def slice : Slice := ⟨31260216080, 31263492763, 106110129219, 106121773166, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204793 := by decide +kernel

def plan : Schedule 31260216080 31263492763 106110129219 106121773166 :=
  .leaf slice bounds.1

end Direct300.S9114
