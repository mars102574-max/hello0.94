import Direct300.Schedule

namespace Direct300.S1531

def slice : Slice := ⟨5702072965, 5705620229, 17811050411, 17822695420, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221704 := by decide +kernel

def plan : Schedule 5702072965 5705620229 17811050411 17822695420 :=
  .leaf slice bounds.1

end Direct300.S1531
