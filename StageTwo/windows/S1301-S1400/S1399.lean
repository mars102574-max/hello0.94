import Direct300.Schedule

namespace Direct300.S1399

def slice : Slice := ⟨5232864289, 5236426377, 16273909167, 16285554174, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222631 := by decide +kernel

def plan : Schedule 5232864289 5236426377 16273909167 16285554174 :=
  .leaf slice bounds.1

end Direct300.S1399
