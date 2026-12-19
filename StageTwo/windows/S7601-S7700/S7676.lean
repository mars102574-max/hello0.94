import Direct300.Schedule

namespace Direct300.S7676

def slice : Slice := ⟨26531440373, 26534741303, 89366129974, 89377773923, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206309 := by decide +kernel

def plan : Schedule 26531440373 26534741303 89366129974 89377773923 :=
  .leaf slice bounds.1

end Direct300.S7676
