import Direct300.Schedule

namespace Direct300.S0441

def slice : Slice := ⟨1746925389, 1750684112, 5127809110, 5139441079, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234921 := by decide +kernel

def plan : Schedule 1746925389 1750684112 5127809110 5139441079 :=
  .leaf slice bounds.1

end Direct300.S0441
