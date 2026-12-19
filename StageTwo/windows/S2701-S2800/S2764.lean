import Direct300.Schedule

namespace Direct300.S2764

def slice : Slice := ⟨10011620896, 10015073947, 32169347035, 32180992045, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215816 := by decide +kernel

def plan : Schedule 10011620896 10015073947 32169347035 32180992045 :=
  .leaf slice bounds.1

end Direct300.S2764
