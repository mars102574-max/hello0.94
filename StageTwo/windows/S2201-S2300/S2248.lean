import Direct300.Schedule

namespace Direct300.S2248

def slice : Slice := ⟨8221786661, 8225272103, 26160522170, 26172167179, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217841 := by decide +kernel

def plan : Schedule 8221786661 8225272103 26160522170 26172167179 :=
  .leaf slice bounds.1

end Direct300.S2248
