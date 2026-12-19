import Direct300.Schedule

namespace Direct300.S9280

def slice : Slice := ⟨31803936249, 31807210404, 108043024818, 108054668768, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204635 := by decide +kernel

def plan : Schedule 31803936249 31807210404 108043024818 108054668768 :=
  .leaf slice bounds.1

end Direct300.S9280
