import Direct300.Schedule

namespace Direct300.S1171

def slice : Slice := ⟨4417519448, 4421107121, 13619146930, 13630778901, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224230 := by decide +kernel

def plan : Schedule 4417519448 4421107121 13619146930 13630778901 :=
  .leaf slice bounds.1

end Direct300.S1171
