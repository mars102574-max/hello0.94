import Direct300.Schedule

namespace Direct300.S2186

def slice : Slice := ⟨8005550413, 8009040285, 25438531586, 25450176595, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218117 := by decide +kernel

def plan : Schedule 8005550413 8009040285 25438531586 25450176595 :=
  .leaf slice bounds.1

end Direct300.S2186
