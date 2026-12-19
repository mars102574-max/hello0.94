import Direct300.Schedule

namespace Direct300.S8446

def slice : Slice := ⟨29067859801, 29071147190, 98331971014, 98343614965, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205462 := by decide +kernel

def plan : Schedule 29067859801 29071147190 98331971014 98343614965 :=
  .leaf slice bounds.1

end Direct300.S8446
