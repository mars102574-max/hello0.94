import Direct300.Schedule

namespace Direct300.S5232

def slice : Slice := ⟨18400910221, 18404266560, 60908317626, 60919961573, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209772 := by decide +kernel

def plan : Schedule 18400910221 18404266560 60908317626 60919961573 :=
  .leaf slice bounds.1

end Direct300.S5232
