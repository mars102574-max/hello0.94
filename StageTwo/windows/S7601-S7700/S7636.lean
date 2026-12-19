import Direct300.Schedule

namespace Direct300.S7636

def slice : Slice := ⟨26399387949, 26402689622, 88900371997, 88912015946, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206355 := by decide +kernel

def plan : Schedule 26399387949 26402689622 88900371997 88912015946 :=
  .leaf slice bounds.1

end Direct300.S7636
