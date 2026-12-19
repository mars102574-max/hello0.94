import Direct300.Schedule

namespace Direct300.S6884

def slice : Slice := ⟨23911055704, 23914372194, 80144122043, 80155765994, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207281 := by decide +kernel

def plan : Schedule 23911055704 23914372194 80144122043 80155765994 :=
  .leaf slice bounds.1

end Direct300.S6884
