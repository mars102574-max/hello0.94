import Direct300.Schedule

namespace Direct300.S4258

def slice : Slice := ⟨15117468412, 15120855596, 49566991121, 49578636130, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211699 := by decide +kernel

def plan : Schedule 15117468412 15120855596 49566991121 49578636130 :=
  .leaf slice bounds.1

end Direct300.S4258
