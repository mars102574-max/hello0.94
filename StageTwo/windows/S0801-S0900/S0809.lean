import Direct300.Schedule

namespace Direct300.S0809

def slice : Slice := ⟨3108117909, 3111768550, 9408373930, 9420005898, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228166 := by decide +kernel

def plan : Schedule 3108117909 3111768550 9408373930 9420005898 :=
  .leaf slice bounds.1

end Direct300.S0809
