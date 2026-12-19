import Direct300.Schedule

namespace Direct300.S8483

def slice : Slice := ⟨29189482073, 29192768845, 98762797144, 98774441093, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205424 := by decide +kernel

def plan : Schedule 29189482073 29192768845 98762797144 98774441093 :=
  .leaf slice bounds.1

end Direct300.S8483
