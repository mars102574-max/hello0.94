import Direct300.Schedule

namespace Direct300.S6443

def slice : Slice := ⟨22446402916, 22449728936, 75009140354, 75020784307, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207877 := by decide +kernel

def plan : Schedule 22446402916 22449728936 75009140354 75020784307 :=
  .leaf slice bounds.1

end Direct300.S6443
