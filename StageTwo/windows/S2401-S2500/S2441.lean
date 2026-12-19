import Direct300.Schedule

namespace Direct300.S2441

def slice : Slice := ⟨8893211934, 8896684394, 28408008989, 28419654000, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217029 := by decide +kernel

def plan : Schedule 8893211934 8896684394 28408008989 28419654000 :=
  .leaf slice bounds.1

end Direct300.S2441
