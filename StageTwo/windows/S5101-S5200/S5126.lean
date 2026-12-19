import Direct300.Schedule

namespace Direct300.S5126

def slice : Slice := ⟨18044977763, 18048337112, 59674058989, 59685702936, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209960 := by decide +kernel

def plan : Schedule 18044977763 18048337112 59674058989 59685702936 :=
  .leaf slice bounds.1

end Direct300.S5126
