import Direct300.Schedule

namespace Direct300.S1922

def slice : Slice := ⟨7081567429, 7085077830, 22364249097, 22375894108, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219401 := by decide +kernel

def plan : Schedule 7081567429 7085077830 22364249097 22375894108 :=
  .leaf slice bounds.1

end Direct300.S1922
