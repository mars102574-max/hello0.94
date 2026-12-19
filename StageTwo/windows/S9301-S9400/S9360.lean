import Direct300.Schedule

namespace Direct300.S9360

def slice : Slice := ⟨32065821128, 32069094082, 108974540772, 108986184723, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204560 := by decide +kernel

def plan : Schedule 32065821128 32069094082 108974540772 108986184723 :=
  .leaf slice bounds.1

end Direct300.S9360
