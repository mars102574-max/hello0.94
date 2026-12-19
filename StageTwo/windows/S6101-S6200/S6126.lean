import Direct300.Schedule

namespace Direct300.S6126

def slice : Slice := ⟨21390904967, 21394238284, 71318008395, 71329652343, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208333 := by decide +kernel

def plan : Schedule 21390904967 21394238284 71318008395 71329652343 :=
  .leaf slice bounds.1

end Direct300.S6126
