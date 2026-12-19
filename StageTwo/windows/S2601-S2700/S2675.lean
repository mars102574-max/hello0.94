import Direct300.Schedule

namespace Direct300.S2675

def slice : Slice := ⟨9704071635, 9707529776, 31132941197, 31144586204, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216134 := by decide +kernel

def plan : Schedule 9704071635 9707529776 31132941197 31144586204 :=
  .leaf slice bounds.1

end Direct300.S2675
