import Direct300.Schedule

namespace Direct300.S2249

def slice : Slice := ⟨8225272103, 8228757475, 26172167179, 26183812190, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217836 := by decide +kernel

def plan : Schedule 8225272103 8228757475 26172167179 26183812190 :=
  .leaf slice bounds.1

end Direct300.S2249
