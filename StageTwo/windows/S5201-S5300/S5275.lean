import Direct300.Schedule

namespace Direct300.S5275

def slice : Slice := ⟨18545207546, 18548562684, 61409007448, 61420651400, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209697 := by decide +kernel

def plan : Schedule 18545207546 18548562684 61409007448 61420651400 :=
  .leaf slice bounds.1

end Direct300.S5275
