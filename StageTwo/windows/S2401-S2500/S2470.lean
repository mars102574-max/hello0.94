import Direct300.Schedule

namespace Direct300.S2470

def slice : Slice := ⟨8993887252, 8997357858, 28745714265, 28757359274, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216913 := by decide +kernel

def plan : Schedule 8993887252 8997357858 28745714265 28757359274 :=
  .leaf slice bounds.1

end Direct300.S2470
