import Direct300.Schedule

namespace Direct300.S4762

def slice : Slice := ⟨16820216019, 16823586245, 55435661404, 55447305356, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210640 := by decide +kernel

def plan : Schedule 16820216019 16823586245 55435661404 55447305356 :=
  .leaf slice bounds.1

end Direct300.S4762
