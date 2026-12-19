import Direct300.Schedule

namespace Direct300.S5103

def slice : Slice := ⟨17967704781, 17971064792, 59406248153, 59417892100, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210001 := by decide +kernel

def plan : Schedule 17967704781 17971064792 59406248153 59417892100 :=
  .leaf slice bounds.1

end Direct300.S5103
