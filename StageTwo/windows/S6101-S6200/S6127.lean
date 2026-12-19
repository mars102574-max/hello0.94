import Direct300.Schedule

namespace Direct300.S6127

def slice : Slice := ⟨21394238284, 21397571578, 71329652343, 71341296293, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208331 := by decide +kernel

def plan : Schedule 21394238284 21397571578 71329652343 71341296293 :=
  .leaf slice bounds.1

end Direct300.S6127
