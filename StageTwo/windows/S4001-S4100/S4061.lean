import Direct300.Schedule

namespace Direct300.S4061

def slice : Slice := ⟨14449496250, 14452890534, 47272924264, 47284569273, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212143 := by decide +kernel

def plan : Schedule 14449496250 14452890534 47272924264 47284569273 :=
  .leaf slice bounds.1

end Direct300.S4061
