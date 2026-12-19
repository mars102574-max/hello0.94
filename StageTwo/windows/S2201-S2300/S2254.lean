import Direct300.Schedule

namespace Direct300.S2254

def slice : Slice := ⟨8242698259, 8246183279, 26230392228, 26242037236, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217814 := by decide +kernel

def plan : Schedule 8242698259 8246183279 26230392228 26242037236 :=
  .leaf slice bounds.1

end Direct300.S2254
