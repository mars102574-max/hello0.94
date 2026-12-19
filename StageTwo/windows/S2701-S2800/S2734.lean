import Direct300.Schedule

namespace Direct300.S2734

def slice : Slice := ⟨9908003141, 9911457887, 31819996753, 31831641761, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215922 := by decide +kernel

def plan : Schedule 9908003141 9911457887 31819996753 31831641761 :=
  .leaf slice bounds.1

end Direct300.S2734
