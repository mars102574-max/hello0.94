import Direct300.Schedule

namespace Direct300.S7039

def slice : Slice := ⟨24424864715, 24428178012, 81948934200, 81960578151, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207082 := by decide +kernel

def plan : Schedule 24424864715 24428178012 81948934200 81960578151 :=
  .leaf slice bounds.1

end Direct300.S7039
