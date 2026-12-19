import Direct300.Schedule

namespace Direct300.S2414

def slice : Slice := ⟨8799431107, 8802905314, 28093593737, 28105238745, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217138 := by decide +kernel

def plan : Schedule 8799431107 8802905314 28093593737 28105238745 :=
  .leaf slice bounds.1

end Direct300.S2414
