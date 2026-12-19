import Direct300.Schedule

namespace Direct300.S1480

def slice : Slice := ⟨5521018900, 5524571720, 17217154930, 17228799938, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222052 := by decide +kernel

def plan : Schedule 5521018900 5524571720 17217154930 17228799938 :=
  .leaf slice bounds.1

end Direct300.S1480
