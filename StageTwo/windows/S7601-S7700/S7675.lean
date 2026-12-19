import Direct300.Schedule

namespace Direct300.S7675

def slice : Slice := ⟨26528139424, 26531440373, 89354486023, 89366129974, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206310 := by decide +kernel

def plan : Schedule 26528139424 26531440373 89354486023 89366129974 :=
  .leaf slice bounds.1

end Direct300.S7675
