import Direct300.Schedule

namespace Direct300.S2765

def slice : Slice := ⟨10015073947, 10018526941, 32180992045, 32192637054, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215813 := by decide +kernel

def plan : Schedule 10015073947 10018526941 32180992045 32192637054 :=
  .leaf slice bounds.1

end Direct300.S2765
