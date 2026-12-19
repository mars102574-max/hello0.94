import Direct300.Schedule

namespace Direct300.S5651

def slice : Slice := ⟨19804825701, 19808170759, 65787132426, 65798776377, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209067 := by decide +kernel

def plan : Schedule 19804825701 19808170759 65787132426 65798776377 :=
  .leaf slice bounds.1

end Direct300.S5651
