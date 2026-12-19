import Direct300.Schedule

namespace Direct300.S2661

def slice : Slice := ⟨9655651523, 9659110483, 30969911062, 30981556074, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216185 := by decide +kernel

def plan : Schedule 9655651523 9659110483 30969911062 30981556074 :=
  .leaf slice bounds.1

end Direct300.S2661
